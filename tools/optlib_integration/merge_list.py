#!/usr/bin/env python3
"""Initialize once, validate, and render the Optlib merge ledger.

Default: render MERGE_LIST.md from the existing merge-list.json without changing
the ledger. --init creates the ledger only if it does not exist. No Lean checks
are executed and no statuses are automatically promoted.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[2]
INVENTORY = ROOT / 'docs/optlib-integration/source-inventory.json'
LEDGER = ROOT / 'docs/optlib-integration/merge-list.json'
REPORT = ROOT / 'MERGE_LIST.md'
STATES = {
    'pending': '待处理', 'designing': '接口设计中', 'porting': '迁移与证明中',
    'verifying': '验收中', 'merged': '已合并', 'blocked': '阻塞',
}
GATES = ('source_contract', 'proof', 'source_recovery', 'regression', 'axiom_audit')
DECISIONS = ('reuse_existing', 'extend_existing', 'promote_or_abstract',
             'keep_source', 'keep_local', 'remove')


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
        'schema_version': 1, 'working_branch': 'optlib-merge',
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


def render(ledger, inventory):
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
        '| 状态 | 数量 |', '| --- | ---: |',
    ]
    lines += [f'| {label} | {counts[key]} |' for key, label in STATES.items()]
    lines += ['', '## 怎样认定已经 merge', '',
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
        lines += ['| 完成 | ID | 原始声明 | 类型 | 状态 | 目标接口 | 核验通过 | 备注 |',
                  '| --- | --- | --- | --- | --- | --- | --- | --- |']
        for row in file_rows:
            s = row['source']
            name = s['name_token'] or f"匿名 {s['kind']}（行 {s['line']}）"
            checked = '[x]' if row['status'] == 'merged' else '[ ]'
            target = ', '.join(row['target']['declarations']) or '待确定'
            gates = sum(row['verification'][g]['status'] == 'passed' for g in GATES)
            lines.append(f"| {checked} | {row['id']} | [{cell(name)}]({s['url']}) | {s['kind']} | {STATES[row['status']]} | {cell(target)} | {gates}/5 | {cell(row['notes'])} |")
    lines += ['', '## 维护方式', '',
              '权威账本：[merge-list.json](docs/optlib-integration/merge-list.json)。',
              '原始扫描：[source-inventory.json](docs/optlib-integration/source-inventory.json)。',
              '系统实施方案：[整合计划](docs/optlib-integration/README.zh-CN.md)。', '',
              '修改账本后，在仓库根目录重新生成本文件：', '',
              '```sh', 'python3 tools/optlib_integration/merge_list.py', '```', '',
              '不要直接勾选此生成文件来表示完成。后续精确清点发现新增项时，应显式扩展账本并保留所有既有 ID、状态和失败记录；不能重置账本以提高完成率。', '']
    REPORT.write_text('\n'.join(lines))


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
    render(ledger, inventory)
    counts = Counter(r['status'] for r in ledger['entries'])
    print(json.dumps({'entries': len(ledger['entries']), 'states': dict(counts),
                      'report': str(REPORT)}, ensure_ascii=False))


if __name__ == '__main__':
    main()
