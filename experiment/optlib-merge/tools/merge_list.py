#!/usr/bin/env python3
"""Initialize once, validate, and render the Optlib merge ledger.

Default: validate the ledger/units/effect catalog and render all three merge
reports without changing the ledger. --init creates the ledger only if it does not exist. No Lean checks
are executed and no statuses are automatically promoted.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import quote

import merge_statistics

ROOT = Path(__file__).resolve().parents[3]
INVENTORY = ROOT / 'experiment/optlib-merge/docs/source-inventory.json'
LEDGER = ROOT / 'experiment/optlib-merge/docs/merge-list.json'
REPORT = ROOT / 'experiment/optlib-merge/MERGE_LIST.md'
UNITS = ROOT / 'experiment/optlib-merge/docs/integration-units.json'
UNIT_REPORT = ROOT / 'experiment/optlib-merge/MERGE_UNITS.md'
STATES = {
    'pending': '待处理', 'designing': '接口设计中', 'porting': '迁移与证明中',
    'verifying': '验收中', 'merged': '已合并', 'blocked': '阻塞',
}
GATES = ('source_contract', 'proof', 'source_recovery', 'regression', 'axiom_audit')
DECISIONS = ('reuse_existing', 'extend_existing', 'promote_or_abstract',
             'keep_source', 'keep_local', 'remove')


def validate_units(plan, ledger):
    if plan.get('working_branch', 'optlib-merge') != 'optlib-merge':
        raise ValueError('Unexpected unit-plan working branch')
    if plan['source_commit'] != ledger['source_commit']:
        raise ValueError('Unit plan source mismatch')
    units = {u['id']: u for u in plan['units']}
    if len(units) != len(plan['units']):
        raise ValueError('Duplicate integration-unit ID')
    sources = {r['id']: r for r in ledger['entries']}
    visited, active = set(), set()

    def visit(uid):
        if uid not in units:
            raise ValueError(f'Unknown unit dependency: {uid}')
        if uid in active:
            raise ValueError(f'Integration-unit dependency cycle: {uid}')
        if uid in visited:
            return
        active.add(uid)
        u = units[uid]
        deps = u['statement_dependencies'] + u['proof_dependencies']
        for dep in deps:
            visit(dep)
        if u['status'] == 'accepted' and any(units[d]['status'] != 'accepted' for d in deps):
            raise ValueError(f'{uid}: unaccepted prerequisite')
        active.remove(uid)
        visited.add(uid)

    for uid, u in units.items():
        if u['status'] not in ('proposed', 'frozen', 'implementing', 'verifying', 'accepted', 'blocked'):
            raise ValueError(f'{uid}: invalid unit status')
        if not u['source_ids'] or len(u['source_ids']) != len(set(u['source_ids'])):
            raise ValueError(f'{uid}: missing/duplicate sources')
        for sid in u['source_ids']:
            if sid not in sources or uid not in sources[sid].get('decomposition', {}).get('unit_ids', []):
                raise ValueError(f'{uid}: missing reciprocal source mapping: {sid}')
        if u['status'] == 'accepted':
            if u['interface_status'] != 'frozen' or not re.fullmatch(r'[0-9a-f]{40}', u['target']['commit'] or ''):
                raise ValueError(f'{uid}: accepted unit needs frozen interface and target commit')
            if not u['target']['files'] or not u['target']['declarations']:
                raise ValueError(f'{uid}: accepted unit needs actual target mapping')
            if not all(u['verification'][g]['status'] == 'passed' and u['verification'][g]['evidence']
                       for g in ('interface_review', 'compile', 'proof', 'regression', 'axiom_audit')):
                raise ValueError(f'{uid}: missing unit acceptance evidence')
        visit(uid)
    for sid, row in sources.items():
        decomposition = row.get('decomposition', {'status': 'unreviewed', 'unit_ids': []})
        if decomposition['status'] not in ('unreviewed', 'proposed', 'frozen', 'not_needed'):
            raise ValueError(f'{sid}: invalid decomposition status')
        links = decomposition['unit_ids']
        if len(links) != len(set(links)):
            raise ValueError(f'{sid}: duplicate unit link')
        for uid in links:
            if uid not in units or sid not in units[uid]['source_ids']:
                raise ValueError(f'{sid}: missing reciprocal unit mapping: {uid}')
        if decomposition['status'] == 'not_needed' and (links or not decomposition.get('rationale', '').strip()):
            raise ValueError(f'{sid}: direct integration needs a reason and no artificial units')
        if decomposition['status'] == 'frozen' and (not links or any(units[u]['interface_status'] != 'frozen' for u in links)):
            raise ValueError(f'{sid}: frozen mapping needs frozen nonempty interfaces')
        if row['status'] == 'merged':
            if decomposition['status'] not in ('frozen', 'not_needed'):
                raise ValueError(f'{sid}: unresolved decomposition cannot be merged')
            if any(units[u]['status'] != 'accepted' for u in links):
                raise ValueError(f'{sid}: unfinished child units cannot complete the source')
    return units


def initialize(inventory):
    if LEDGER.exists():
        raise ValueError('Ledger already exists; refusing to overwrite merge decisions.')
    entries = []
    for source_file in inventory['files']:
        for declaration in source_file['declaration_candidates']:
            source_url = (inventory['source_repository'] + '/blob/' + inventory['source_commit']
                          + '/' + quote(source_file['path'], safe='/')
                          + '#L' + str(declaration['line']))
            entries.append({
                'id': f'OPTLIB-{len(entries) + 1:04d}',
                'source_identity': declaration['source_id'],
                'source': {
                    'path': source_file['path'], 'line': declaration['line'],
                    'kind': declaration['kind'], 'name_token': declaration['name_token'],
                    'source_line': declaration['source_line'],
                    'sha256': source_file['sha256'], 'url': source_url,
                },
                'status': 'pending', 'decision': None,
                'target': {'files': [], 'declarations': [], 'commit': None},
                'verification': {g: {'status': 'pending', 'evidence': []} for g in GATES},
                'notes': '',
            })
    ledger = {
        'schema_version': 2, 'working_branch': 'optlib-merge',
        'source_repository': inventory['source_repository'],
        'source_commit': inventory['source_commit'],
        'coverage': 'lexical source declarations; elaborated names/types and generated declarations remain to be reconciled',
        'entries': entries,
    }
    LEDGER.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + '\n')


def validate(ledger, inventory):
    if ledger['working_branch'] != 'optlib-merge':
        raise ValueError('Unexpected working branch')
    if ledger['source_commit'] != inventory['source_commit']:
        raise ValueError('Source snapshot mismatch: reconcile explicitly instead of resetting the ledger')
    expected = {d['source_id']: (f, d) for f in inventory['files'] for d in f['declaration_candidates']}
    rows = ledger['entries']
    ids = [r['id'] for r in rows]
    source_ids = [r['source_identity'] for r in rows]
    if len(ids) != len(set(ids)) or len(source_ids) != len(set(source_ids)):
        raise ValueError('Duplicate ledger ID or source identity')
    if set(source_ids) != set(expected):
        raise ValueError('Missing or unexpected source declarations: do not drop failed items')
    for row in rows:
        f, d = expected[row['source_identity']]
        if (row['source']['path'], row['source']['line'], row['source']['kind'], row['source']['sha256'], row['source']['name_token'], row['source']['source_line']) != (
                f['path'], d['line'], d['kind'], f['sha256'], d['name_token'], d['source_line']):
            raise ValueError(f"{row['id']}: source identity was edited")
        if row['status'] not in STATES:
            raise ValueError(f"{row['id']}: unknown status")
        if row['decision'] is not None and row['decision'] not in DECISIONS:
            raise ValueError(f"{row['id']}: unknown decision")
        for g in GATES:
            gate = row['verification'][g]
            if gate['status'] not in ('pending', 'passed', 'failed'):
                raise ValueError(f"{row['id']}: unknown {g} gate state")
            if gate['status'] == 'passed' and not gate['evidence']:
                raise ValueError(f"{row['id']}: passed {g} gate needs evidence references")
        if row['status'] == 'merged':
            if row['decision'] is None:
                raise ValueError(f"{row['id']}: merged entry needs a decision")
            if not re.fullmatch(r'[0-9a-f]{40}', row['target']['commit'] or ''):
                raise ValueError(f"{row['id']}: merged entry needs a target commit")
            if not all(row['verification'][g]['status'] == 'passed' for g in GATES):
                raise ValueError(f"{row['id']}: all five acceptance gates must pass")
            if row['decision'] == 'remove':
                if not row['notes'].strip():
                    raise ValueError(f"{row['id']}: removal needs a reason and recovery evidence")
            elif not row['target']['files'] or not row['target']['declarations']:
                raise ValueError(f"{row['id']}: merged entry needs target files and declarations")


def cell(value):
    return str(value).replace('|', '&#124;').replace('\n', '<br>').replace('`', '&#96;')


def render(ledger, inventory, plan):
    units = {u['id']: u for u in plan['units']}
    rows = ledger['entries']
    counts = Counter(r['status'] for r in rows)
    conclusions = [r for r in rows if r['source']['kind'] in ('theorem', 'lemma')]
    passed_conclusions = sum(r['status'] == 'merged' for r in conclusions)
    lines = [
        '# Optlib 合并清单', '',
        '> 后续看这一份清单追踪进度。只有“已合并”且复选框为 `[x]` 的行计入完成。', '',
        f"- 工作分支：`{ledger['working_branch']}`。",
        f"- 来源固定提交：[`{ledger['source_commit'][:12]}`]({ledger['source_repository']}/tree/{ledger['source_commit']})。",
        f"- 原始 theorem/lemma：**{len(conclusions)}** 项；已合并 **{passed_conclusions}** 项。",
        f"- 全部声明候选：**{len(rows)}** 项；已合并 **{counts['merged']}** 项；涉及 **{inventory['source_files']}** 个来源文件。",
        '- 定义、class、structure、instance 也在清单中，避免只迁移定理却遗漏它们的接口依赖。',
        '- 目前是对固定源代码的词法清点；自动生成声明和完整 Lean 类型仍待 elaborator 校准。',
        '- 原名为源码中的名称 token，未必是 elaborated 完整限定名；点击“原始代码”看完整上下文。', '',
        '- 当前只在本地维护；推进顺序见 [MERGE_ORDER.md](MERGE_ORDER.md)，首批为 Calculation。',
        f"- 已通过目标版本证明检查 **{sum(r['verification']['proof']['status'] == 'passed' for r in rows)}** 项；原始完整合同验收另计。", '',
        f"- 已拟定 **{len(units)}** 个入库单元，已验收 **{sum(u['status'] == 'accepted' for u in units.values())}** 个；拆分设计见 [MERGE_UNITS.md](MERGE_UNITS.md)。",
        '- 原声明覆盖与入库单元分开计数；支持一对多、多对一，子单元完成不自动代表原声明完成。', '',
        '| 状态 | 数量 |', '| --- | ---: |',
    ]
    lines += [f'| {label} | {counts[key]} |' for key, label in STATES.items()]
    lines += ['', '## 归并效果：原来多少条，入库后多少条', '',
              '逐批对比和多对一明细见 [MERGE_STATISTICS.md](MERGE_STATISTICS.md)。该表从账本生成，',
              '分别统计原 theorem/lemma、新增公共定理、复用既有定理、归并组数与拆分；实现范围和最终验收范围分开报告。', '',
              '## 怎样认定已经 merge', '',
              '复用已有 API 也可以完成，不要求一个来源声明对应一个新增名字。每项必须记录处理决定、',
              '最终目标提交与接口，以及完整原陈述核对、证明、原声明恢复、消费者回归、公理审计五项证据。',
              '删除重复声明也必须保留其数学内容的恢复证据；失败或阻塞项一直留在清单中。', '',
              '状态由维护者依据真实证据更新，渲染脚本不执行 Lean，也不能代替证据的正确性审查。', '',
              '## 按原文件浏览', '', '| 原文件 | 结论数 | 全部候选 | 已合并 |', '| --- | ---: | ---: | ---: |']
    for index, source_file in enumerate(inventory['files'], 1):
        file_rows = [r for r in rows if r['source']['path'] == source_file['path']]
        n_conclusions = sum(r['source']['kind'] in ('theorem', 'lemma') for r in file_rows)
        n_merged = sum(r['status'] == 'merged' for r in file_rows)
        lines.append(f"| [{cell(source_file['path'])}](#file-{index:02d}) | {n_conclusions} | {len(file_rows)} | {n_merged} |")
    for index, source_file in enumerate(inventory['files'], 1):
        file_rows = [r for r in rows if r['source']['path'] == source_file['path']]
        lines += ['', f'<a id="file-{index:02d}"></a>', '', f"## {source_file['path']}", '']
        if not file_rows:
            lines += ['仅包含 imports，没有识别到独立声明候选。', '']
            continue
        lines += ['| 完成 | ID | 原始声明 | 类型 | 状态 | 入库单元验收 | 目标接口 | 核验通过 | 备注 |',
                  '| --- | --- | --- | --- | --- | --- | --- | --- | --- |']
        for row in file_rows:
            s = row['source']
            name = s['name_token'] or f"匿名 {s['kind']}（行 {s['line']}）"
            checked = '[x]' if row['status'] == 'merged' else '[ ]'
            target = ', '.join(row['target']['declarations']) or '待确定'
            gates = sum(row['verification'][g]['status'] == 'passed' for g in GATES)
            decomp = row.get('decomposition', {'status': 'unreviewed', 'unit_ids': []})
            links = decomp['unit_ids']
            if links:
                accepted = sum(units[u]['status'] == 'accepted' for u in links)
                progress = f"[{accepted}/{len(links)}](MERGE_UNITS.md#source-{row['id'].lower()})（{decomp['status']}）"
            else:
                progress = '不需拆分（已审查）' if decomp['status'] == 'not_needed' else '待审查'
            lines.append(f"| {checked} | {row['id']} | [{cell(name)}]({s['url']}) | {s['kind']} | {STATES[row['status']]} | {progress} | {cell(target)} | {gates}/5 | {cell(row['notes'])} |")
    lines += ['', '## 维护方式', '',
              '权威账本：[merge-list.json](docs/merge-list.json)。',
              '原始扫描：[source-inventory.json](docs/source-inventory.json)。',
              '系统实施方案：[整合计划](docs/README.zh-CN.md)。', '',
              '修改账本后，在仓库根目录重新生成本文件：', '',
              '```sh', 'python3 experiment/optlib-merge/tools/merge_list.py', '```', '',
              '不要直接勾选此生成文件来表示完成。后续精确清点发现新增项时，应显式扩展账本并保留所有既有 ID、状态和失败记录；不能重置账本以提高完成率。', '']
    REPORT.write_text('\n'.join(lines))
    unit_lines = ['# Optlib 入库单元与拆分清单', '',
                  f"> 已进入实现/验收的单元：{sum(u['status'] in ('implementing', 'verifying', 'accepted') for u in units.values())}；已最终验收：{sum(u['status'] == 'accepted' for u in units.values())}。编译与来源合同验收分别记录。", '',
                  '原声明清单保留 [815 项来源记录](MERGE_LIST.md)。下表是多对多设计图，不是新增定理数量，',
                  '也不是 M2F 的最终 proof-unit manifest。数学主题内的职责可分离，不意味着每条引理新建文件。', '',
                  '本图尚未覆盖完整外部前置项（例如 canonical owner、prox、实例与表示桥接），不能直接作为可执行调度队列。', '',
                  '规则与案例：[拆分设计](docs/DECOMPOSITION.zh-CN.md)。', '',
                  '原结论数与实际公共定理数：[归并效果统计](MERGE_STATISTICS.md)；设计单元数不等于 theorem 数。', '',
                  '| 单元 | 数学职责 | 来源记录 | 陈述依赖 | 证明依赖 | 状态 |',
                  '| --- | --- | --- | --- | --- | --- |']
    labels = {'proposed': '拟定', 'frozen': '已冻结', 'implementing': '实现中', 'verifying': '验收中', 'accepted': '已验收', 'blocked': '阻塞'}
    for u in plan['units']:
        unit_lines.append(f"| [{u['id']}](#unit-{u['id'].lower()}) | {cell(u['title'])} | {', '.join(u['source_ids'])} | {', '.join(u['statement_dependencies']) or '—'} | {', '.join(u['proof_dependencies']) or '—'} | {labels[u['status']]} |")
    for u in plan['units']:
        unit_lines += ['', f'<a id="unit-{u["id"].lower()}"></a>', '', f"## {u['id']} · {u['title']}", '',
                       f"- 性质：{u['kind']}；接口：{u['interface_status']}；状态：{labels[u['status']]}。",
                       f"- 预期边界：{u['interface_goal']}",
                       f"- Owner（接口 {u['interface_status']}）：{u['owner_direction']}",
                       f"- 拆分依据：{u['rationale']}",
                       f"- 语义审查重点：{u['review_questions']}", '']
    unit_lines += ['', '## 原声明到入库单元', '']
    for row in rows:
        decomp = row.get('decomposition', {})
        if not decomp.get('unit_ids'):
            continue
        name = row['source']['name_token'] or '匿名 instance'
        unit_lines += [f'<a id="source-{row["id"].lower()}"></a>', '',
                       f"### {row['id']} · {name}", '',
                       f"[原始代码]({row['source']['url']}) · 映射状态：{decomp['status']}", '',
                       *[f"- [{uid}](#unit-{uid.lower()})：{units[uid]['title']}（{labels[units[uid]['status']]}）" for uid in decomp['unit_ids']], '',
                       decomp.get('rationale', ''), '']
    UNIT_REPORT.write_text('\n'.join(unit_lines))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--init', action='store_true')
    args = parser.parse_args()
    branch = subprocess.check_output(['git', '-C', str(ROOT), 'branch', '--show-current'], text=True).strip()
    if branch != 'optlib-merge':
        raise ValueError('Write operations are restricted to optlib-merge')
    inventory = json.loads(INVENTORY.read_text())
    if args.init:
        initialize(inventory)
    ledger = json.loads(LEDGER.read_text())
    validate(ledger, inventory)
    plan = json.loads(UNITS.read_text()) if UNITS.exists() else {'source_commit': ledger['source_commit'], 'units': []}
    validate_units(plan, ledger)
    statistics = merge_statistics.render(ledger, plan, ROOT)
    render(ledger, inventory, plan)
    counts = Counter(r['status'] for r in ledger['entries'])
    print(json.dumps({'entries': len(ledger['entries']), 'states': dict(counts),
                      'report': str(REPORT), 'theorem_effects': {k: v for k, v in statistics['implementation'].items() if k != 'groups'},
                      'statistics_report': str(merge_statistics.REPORT)}, ensure_ascii=False))


if __name__ == '__main__':
    main()
