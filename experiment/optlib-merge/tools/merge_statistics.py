#!/usr/bin/env python3
"""Derive theorem integration metrics from the source ledger and reviewed API catalog.

Imported by merge_list.py. Does not run Lean, infer semantic equivalence from names,
change acceptance states, or count a planned mapping as an implementation.
"""
from collections import Counter, defaultdict
import json
import hashlib
from pathlib import Path
import re
import subprocess
from owner_revisions import assert_historical_owner, validated_revision, check_current
from source_resource_guard import require_public_owner

BASE = Path(__file__).resolve().parents[1]
CATALOG = BASE / 'docs/merge-effects.json'
DATA = BASE / 'docs/merge-statistics.json'
REPORT = BASE / 'MERGE_STATISTICS.md'
IMPLEMENTATION_GATES = ('proof', 'source_recovery', 'regression', 'axiom_audit')


def implemented(row):
    return (row['source']['kind'] in ('theorem', 'lemma')
            and row['status'] in ('verifying', 'merged')
            and all(row['verification'][g]['status'] == 'passed'
                    for g in IMPLEMENTATION_GATES))


def metrics(rows, targets):
    """Count a bipartite graph; a split is never mislabelled as deduplication."""
    by_source = {r['id']: set(r['target']['declarations']) for r in rows}
    by_target = defaultdict(set)
    for sid, names in by_source.items():
        for name in names:
            by_target[name].add(sid)
    seen, groups = set(), []
    for sid in sorted(by_source):
        if sid in seen:
            continue
        sources, names, todo = set(), set(), [sid]
        while todo:
            current = todo.pop()
            if current in sources:
                continue
            sources.add(current)
            for name in by_source[current]:
                names.add(name)
                todo.extend(by_target[name] - sources)
        seen.update(sources)
        shape = ('one_to_one' if len(sources) == len(names) == 1 else
                 'many_to_one' if len(names) == 1 else
                 'one_to_many' if len(sources) == 1 else 'many_to_many')
        groups.append({'shape': shape, 'source_ids': sorted(sources),
                       'target_declarations': sorted(names)})
    used = set(by_target)
    helpers = [t for t in targets.values() if t['role'] == 'public_helper']
    fresh = {n for n in used if targets[n]['origin'] == 'new_public'}
    existing = used - fresh
    shape_counts = Counter(g['shape'] for g in groups)
    all_single_target = all(g['shape'] in ('one_to_one', 'many_to_one') for g in groups)
    return {
        'source_theorems': len(rows), 'distinct_public_source_interfaces': len(used),
        'new_public_source_interfaces': len(fresh), 'existing_public_interfaces_reused': len(existing),
        'existing_public_definition_interfaces_reused': sum(targets[n].get('declaration_kind','theorem') == 'definition' for n in existing),
        'existing_public_theorem_interfaces_reused': sum(targets[n].get('declaration_kind','theorem') == 'theorem' for n in existing),
        'many_to_one_definition_reuse_groups': sum(g['shape']=='many_to_one' and any(targets[n].get('declaration_kind','theorem')=='definition' for n in g['target_declarations']) for g in groups),
        'many_to_one_theorem_groups': sum(g['shape']=='many_to_one' and all(targets[n].get('declaration_kind','theorem')=='theorem' for n in g['target_declarations']) for g in groups),
        'extra_source_entrypoints_into_theorems': sum(len(g['source_ids'])-1 for g in groups if g['shape']=='many_to_one' and all(targets[n].get('declaration_kind','theorem')=='theorem' for n in g['target_declarations'])),
        'new_public_helpers': sum(t['origin'] == 'new_public' for t in helpers),
        'new_public_theorems_including_helpers': len(fresh) + sum(t['origin'] == 'new_public' for t in helpers),
        'many_to_one_groups': shape_counts['many_to_one'],
        'sources_in_many_to_one_groups': sum(len(g['source_ids']) for g in groups if g['shape'] == 'many_to_one'),
        'one_to_one_groups': shape_counts['one_to_one'],
        'one_to_many_groups': shape_counts['one_to_many'], 'many_to_many_groups': shape_counts['many_to_many'],
        'extra_source_entrypoints_consolidated': sum(len(g['source_ids']) - 1 for g in groups if g['shape'] == 'many_to_one'),
        'interface_reduction_percent': (100 * (len(rows) - len(used)) / len(rows)
                                        if rows and all_single_target and not helpers else None),
        'groups': groups,
    }


def primary_source_ids(annotation, unit):
    ids = annotation.get('source_ids', unit['source_ids'])
    if len(ids) != len(set(ids)) or not set(ids) <= set(unit['source_ids']):
        raise ValueError(f"{unit['id']}: primary effect IDs must be unique members of the unit")
    return ids


def build(ledger, plan, root):
    revision_context = validated_revision(root)
    catalog = json.loads(CATALOG.read_text())
    if catalog['source_commit'] != ledger['source_commit']:
        raise ValueError('Effect catalog source mismatch')
    rows = {r['id']: r for r in ledger['entries']}
    units = {u['id']: u for u in plan['units']}
    targets, covered, batches = {}, set(), []
    for annotation in catalog['batches']:
        uid = annotation['unit_id']
        unit = units[uid]
        primary_ids = primary_source_ids(annotation, unit)
        selected = [rows[s] for s in primary_ids if rows[s]['source']['kind'] in ('theorem', 'lemma')]
        if covered.intersection(r['id'] for r in selected):
            raise ValueError(f'{uid}: duplicate primary source-effect action')
        if not selected or not all(implemented(r) for r in selected):
            raise ValueError(f'{uid}: effect annotation requires implemented/recovered source theorems')
        local = {t['declaration']: t for t in annotation['targets']}
        if len(local) != len(annotation['targets']):
            raise ValueError(f'{uid}: duplicate target annotation')
        linked = set()
        for row in selected:
            if not row['target']['declarations']:
                raise ValueError(f"{row['id']}: missing target")
            for name in row['target']['declarations']:
                t = local[name]
                if t['role'] != 'source_interface' or t['file'] not in row['target']['files']:
                    raise ValueError(f"{row['id']}: target owner/role mismatch")
                linked.add(name)
            if row['target']['commit'] != unit['target']['commit']:
                raise ValueError(f"{row['id']}: reconcile effect mapping at target commit explicitly")
        if linked != set(unit['target']['declarations']):
            raise ValueError(f'{uid}: unit/ledger target mismatch')
        if linked != {n for n, t in local.items() if t['role'] == 'source_interface'}:
            raise ValueError(f'{uid}: unlinked source interface')
        prior_names = set(targets)
        for name, target in local.items():
            require_public_owner(root, target['file'], name)
            if target['origin'] not in ('new_public', 'existing_public') or target['role'] not in ('source_interface', 'public_helper'):
                raise ValueError(f'{uid}: invalid public target category')
            if name in targets and targets[name] != target:
                raise ValueError(f'{name}: inconsistent shared owner/category')
            if not (root / target['file']).is_file():
                raise ValueError(f'{name}: missing owner file')
            targets[name] = target
        m = metrics(selected, local)
        m['new_public_theorems_introduced_in_batch'] = sum(t['origin'] == 'new_public' and n not in prior_names for n,t in local.items())
        m['existing_public_interfaces_first_reused_in_batch'] = sum(t['origin'] == 'existing_public' and n not in prior_names for n,t in local.items())
        m['prior_batch_public_interfaces_reused'] = len(set(local) & prior_names)
        if annotation['consolidation_kind'] == 'real_specialization':
            for group in m['groups']:
                names = {rows[s]['source']['name_token'] for s in group['source_ids']}
                target = group['target_declarations'][0]
                if group['shape'] != 'many_to_one' or names != {target, target + "'"}:
                    raise ValueError(f'{uid}: specialization annotation needs explicit re-review')
        elif annotation['consolidation_kind'] in ('canonical_composition', 'mixed_product_reuse', 'filter_specialization'):
            expected_notes = {'+'.join(g['source_ids']) for g in m['groups'] if g['shape'] != 'one_to_one'}
            notes = annotation.get('group_notes', {})
            if set(notes) != expected_notes or not all(str(note).strip() for note in notes.values()):
                raise ValueError(f'{uid}: each nontrivial group needs its own reviewed rationale')
        elif annotation['consolidation_kind'] != 'interface_normalization':
            raise ValueError(f'{uid}: record an explicit integration rationale')
        covered.update(r['id'] for r in selected)
        batches.append({'unit_id': uid, 'title': unit['title'], 'status': unit['status'],
                        'target_commit': unit['target']['commit'], 'metrics': m,
                        'meaning': annotation['meaning'], 'preservation': annotation['preservation'],
                        'group_notes': annotation.get('group_notes', {}),
                        'evidence': sorted({e for r in selected for g in IMPLEMENTATION_GATES
                                            for e in r['verification'][g]['evidence']})})
    expected = {r['id'] for r in rows.values() if implemented(r)}
    from source_resource_guard import validate_resources, partition
    resource_ids, resource_reports = validate_resources(catalog, rows, units, root, revision_context, implemented)
    partition(expected, covered, resource_ids)
    # These are complete new owner modules, not a regex count across arbitrary Lean syntax.
    # Demand explicit reconciliation if additional public theorems appear there.
    for owner in catalog['complete_new_owner_modules']:
        text = (root / owner).read_text()
        names = re.findall(r'^theorem\s+([^\s(]+)', text, re.MULTILINE)
        wanted = {n for n, t in targets.items() if t['file'] == owner and t['origin'] == 'new_public'}
        if len(names) != len(set(names)) or set(names) != wanted:
            raise ValueError(f'{owner}: public theorem catalog/source mismatch; explicitly reconcile new helpers')
        commits = {units[a['unit_id']]['target']['commit'] for a in catalog['batches']
                   if any(t['file'] == owner for t in a['targets'])}
        for commit in commits:
            assert_historical_owner(root, owner, commit, text, declarations=sorted(wanted), context=revision_context)
    data_effects, data_covered = [], set()
    for annotation in catalog.get('data_batches', []):
        unit = units[annotation['unit_id']]
        ids = annotation['source_ids']
        if len(ids)!=len(set(ids)) or not set(ids)<=set(unit['source_ids']) or data_covered.intersection(ids):
            raise ValueError('Invalid or duplicate definition effects')
        selected_data = [rows[s] for s in ids]
        for row in selected_data:
            if row['source']['kind']!='def' or row['status'] not in ('verifying','merged') or not all(row['verification'][g]['status']=='passed' for g in IMPLEMENTATION_GATES):
                raise ValueError('Definition effects require all technical certificates')
            if row['target']['commit']!=unit['target']['commit']:
                raise ValueError('Definition target commit mismatch')
        linked = {n for row in selected_data for n in row['target']['declarations']}
        if linked != {t['declaration'] for t in annotation['targets']}:
            raise ValueError('Definition target mismatch')
        for t in annotation['targets']:
            if t.get('origin','new_public') not in ('new_public','existing_public'):
                raise ValueError('Unknown definition origin')
            if t['role'] not in ('public_definition','source_adapter_definition'):
                raise ValueError('Unknown definition role')
            if t['role'] == 'public_definition':
                require_public_owner(root,t['file'],t['declaration'])
            evidence = t.get('owner_evidence')
            if evidence:
                if t.get('origin') != 'existing_public':
                    raise ValueError('External owner evidence is only for reused definitions')
                if evidence['provider'] == 'mathlib':
                    package = root / '.lake/packages/mathlib'
                    path = package / t['file']
                    pinned = next(p['rev'] for p in json.loads((root/'lake-manifest.json').read_text())['packages'] if p['name']=='mathlib')
                    actual = subprocess.check_output(['git','-C',str(package),'rev-parse','HEAD'],text=True).strip()
                    if actual != pinned or evidence['revision'] != pinned:
                        raise ValueError('Reused definition mathlib pin mismatch')
                elif evidence['provider'] == 'lean':
                    if (root/'lean-toolchain').read_text().strip() != evidence['toolchain']:
                        raise ValueError('Reused definition Lean pin mismatch')
                    path = Path(evidence['source_root']) / t['file']
                else:
                    raise ValueError('Unsupported canonical definition provider')
                if hashlib.sha256(path.read_bytes()).hexdigest() != evidence['sha256']:
                    raise ValueError('Reused definition owner source changed')
            else:
                assert_historical_owner(root, t['file'], unit['target']['commit'], declarations=[t['declaration']], context=revision_context)
        data_covered.update(ids)
        data_effects.append({'unit_id':annotation['unit_id'],'source_ids':ids,'meaning':annotation['meaning'],
            'public_definitions':[t for t in annotation['targets'] if t['role']=='public_definition'],
            'new_public_definitions':[t for t in annotation['targets'] if t['role']=='public_definition' and t.get('origin','new_public')=='new_public'],
            'existing_public_definitions':[t for t in annotation['targets'] if t['role']=='public_definition' and t.get('origin')=='existing_public'],
            'source_adapter_definitions':[t for t in annotation['targets'] if t['role']=='source_adapter_definition']})
    selected = [rows[s] for s in sorted(covered)]
    totals = metrics(selected, targets)
    if resource_reports:
        totals.update(source_theorems=len(expected), public_mapped_source_theorems=len(covered),
            source_resource_theorems=len(resource_ids),
            named_source_certificate_count=len({(r['file'],r['declaration'],r['implementation_commit'])
                for b in resource_reports for r in b['resources']}), kernel_private_count=0,
            interface_reduction_denominator=len(covered))
    source_units = {r['id']: {b['unit_id'] for b in batches if any(r['id'] in g['source_ids'] for g in b['metrics']['groups'])} for r in selected}
    cross_notes = catalog.get('cross_batch_group_notes', {})
    expected_cross = set()
    for group in totals['groups']:
        group['unit_ids'] = sorted(set().union(*(source_units[s] for s in group['source_ids'])))
        key = '+'.join(group['source_ids'])
        if len(group['unit_ids']) > 1:
            expected_cross.add(key)
            group['rationale'] = cross_notes.get(key, '')
        else:
            batch = next(b for b in batches if b['unit_id'] == group['unit_ids'][0])
            group['rationale'] = batch['group_notes'].get(key, '泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复')
    if set(cross_notes) != expected_cross or any(not cross_notes[k].strip() for k in expected_cross):
        raise ValueError('Each cross-batch component needs a reviewed rationale')
    conclusions = [r for r in rows.values() if r['source']['kind'] in ('theorem', 'lemma')]
    accepted = [r for r in conclusions if r['status'] == 'merged']
    accepted_ids = {r['id'] for r in accepted}
    accepted_groups = [g for g in totals['groups'] if set(g['source_ids']) <= accepted_ids]
    representations=[]
    for item in catalog.get('representation_batches',[]):
        row=rows[item['source_id']]
        if row['source']['kind'] not in ('class','structure') or row['status'] not in ('verifying','merged'):
            raise ValueError('Representation effect requires implemented source data')
        if any(row['verification'][g]['status']!='passed' for g in IMPLEMENTATION_GATES):
            raise ValueError('Representation effect requires complete technical gates')
        assert item['raw_fields']==item['raw_data_fields']+item['raw_proof_fields']
        assert item['normalized_fields']==item['normalized_data_fields']+item['normalized_proof_fields']
        assert item['removed_definition_equalities']==item['raw_data_fields']-item['normalized_data_fields']==item['raw_proof_fields']-item['normalized_proof_fields']
        assert_historical_owner(root, item['owner'], item['implementation_commit'], declarations=row['target']['declarations'], context=revision_context)
        representations.append({**item,'status':row['status']})
    if revision_context is not None: check_current(root, revision_context)
    result = {'schema_version': 2 if resource_reports else 1, 'source_commit': ledger['source_commit'],
            'scope': 'theorem/lemma lexical source candidates; implemented counts require four technical gates; final acceptance requires all five source gates and unit acceptance',
            'baseline': {'source_theorems': sum(r['source']['kind']=='theorem' for r in conclusions),
                         'source_lemmas': sum(r['source']['kind']=='lemma' for r in conclusions),
                         'source_theorems_and_lemmas': len(conclusions), 'all_declaration_candidates': len(rows)},
            'implementation': totals, 'batches': batches,
            'not_implemented_source_theorems': len(conclusions)-len(expected),
            'final_acceptance': {'source_theorems': len(accepted),
                                 'fully_accepted_target_groups': len(accepted_groups)},
            'target_catalog': targets,'data_definition_effects':data_effects,'representation_effects':representations,
            'data_definition_scope':'Only explicitly annotated definition migrations; all other definitions/classes/instances remain in the source coverage ledger.'}

    if resource_reports:
        result.update(source_resource_effects=resource_reports,
            source_resource_scope='Named source-layer recovery certificates; excluded from public interface graph, helper cost and compression. No Lean private kernel constants accepted.')
        result['final_acceptance'].update(public_mapped_source_theorems=sum(s in accepted_ids for s in covered),
            source_resource_theorems=sum(s in accepted_ids for s in resource_ids))
    return result


def render(ledger, plan, root):
    stats = build(ledger, plan, root)
    DATA.write_text(json.dumps(stats, ensure_ascii=False, indent=2) + '\n')
    baseline, total, accepted = stats['baseline'], stats['implementation'], stats['final_acceptance']
    rows = {r['id']: r for r in ledger['entries']}
    public_count = total.get('public_mapped_source_theorems',total['source_theorems'])
    mapping_label = '当前公共映射子集' if stats.get('source_resource_effects') else '当前覆盖子集'
    lines = ['# Optlib 定理归并与合库效果', '',
             '> 此表由账本、入库单元和人工记录的归并说明共同生成。数量反映接口整理，数学内容是否保持以合同与恢复证据为准。', '',
             f"原库固定提交 `{ledger['source_commit']}`：{baseline['source_theorems']} 条 theorem + {baseline['source_lemmas']} 条 lemma = **{baseline['source_theorems_and_lemmas']} 条原始结论候选**；连同定义等共 {baseline['all_declaration_candidates']} 项。",
             '这是完整源码的词法清点；已处理的来源文件已有固定原版 Lean 无省略完整类型导出，不能据此宣称全库已完成语义核定。', '',
             '## 已实现范围：原来多少条，最终接口多少条', '',
             '| 批次 | 原 theorem/lemma | 新增公共定理 | 首次复用既有公共接口 | 跨批次复用接口 | 多对一组数 | 参与归并的原定理 | 多对一减少入口 |',
             '| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |']
    for batch in stats['batches']:
        m = batch['metrics']
        lines.append(f"| {batch['unit_id']} | {m['source_theorems']} | {m['new_public_theorems_introduced_in_batch']} | {m['existing_public_interfaces_first_reused_in_batch']} | {m['prior_batch_public_interfaces_reused']} | {m['many_to_one_groups']} | {m['sources_in_many_to_one_groups']} | {m['extra_source_entrypoints_consolidated']} |")
    reduction = (f"{total['interface_reduction_percent']:.1f}%"
                 if total['interface_reduction_percent'] is not None else '不直接计算（包含多对多、拆分或公共辅助定理）')
    lines += [f"| 合计（来源与目标各自去重） | **{public_count}** | **{total['new_public_theorems_including_helpers']}** | **{total['existing_public_interfaces_reused']}** | 按目标去重 | **{total['many_to_one_groups']}** | **{total['sources_in_many_to_one_groups']}** | **{total['extra_source_entrypoints_consolidated']}** |", '',
              f"{mapping_label} **{public_count} → {total['distinct_public_source_interfaces']}**个主接口（新增主接口 {total['new_public_source_interfaces']}、复用既有 {total['existing_public_interfaces_reused']}）；另有{total['new_public_helpers']}条公开helper，新增公共定理总数{total['new_public_theorems_including_helpers']}；压缩率：**{reduction}**。尚有 **{stats['not_implemented_source_theorems']}** 条原 theorem/lemma 未进入上述实现范围。",
              f"既有接口中包含{total['existing_public_theorem_interfaces_reused']}个定理、{total['existing_public_definition_interfaces_reused']}个定义。多对一中{total['many_to_one_definition_reuse_groups']}组为定义构造/消去复用；其余{total['many_to_one_theorem_groups']}组进入公共定理，减少{total['extra_source_entrypoints_into_theorems']}个定理入口，不能把定义复用冒充新定理。",
              f"一对一 {total['one_to_one_groups']} 组，一对多 {total['one_to_many_groups']} 组，多对多 {total['many_to_many_groups']} 组；新增公共辅助定理 {total['new_public_helpers']} 条。",
              f"**最终验收：{accepted['source_theorems']} 条来源结论，{accepted['fully_accepted_target_groups']} 个完整目标组。** 验收状态按来源五项 gate 与所需子单元计算；实现范围与最终验收分别列示。", '',
              f"以上是覆盖子集，不能把 {baseline['source_theorems_and_lemmas']} → {total['distinct_public_source_interfaces']} 当作全库成果。{total['source_theorems']} 个测试恢复 theorem 不计入 {total['new_public_theorems_including_helpers']} 条新增公共 API。直接复用既有定理只计算足以承接原陈述的最终接口，证明中调用 mathlib 引理另作复用说明。", '',
              '跨批次共用目标按全局连通组统计；批次组数不能相加作为全局总数。', '',
              '## 归并与多对多复用的具体对应', '',
              '| 原声明（稳定 ID 与原名） | 统一公共接口 | 原来 → 现在 | 归并依据 |',
              '| --- | --- | ---: | --- |']
    if stats.get('source_resource_effects'):
        resource_lines = ['', '## 来源证明资源（不计公共接口归并）', '',
            f"完整已恢复结论 {total['source_theorems']} = 公共映射来源 {public_count} + 来源证明资源 {total['source_resource_theorems']}。",
            f"来源层具名恢复证书 {total['named_source_certificate_count']} 个；Lean private 内核常量 {total['kernel_private_count']} 个。这些资源未计入公共接口图、公共helper或压缩率。", '',
            '| 来源 | 完整恢复证书 | 用途 |', '| --- | --- | --- |']
        for batch in stats['source_resource_effects']:
            for resource in batch['resources']:
                sid=resource['source_id']; owner=Path(resource['file']).relative_to('experiment/optlib-merge').as_posix()
                resource_lines.append(f"| [{sid}]({rows[sid]['source']['url']}) | [`{resource['declaration']}`]({owner}) | {batch['meaning']} |")
        # Keep the public comparison table contiguous, then place resources after it.
        resource_section = resource_lines
    else:
        resource_section = []
    for group in total['groups']:
        if group['shape'] == 'one_to_one':
            continue
        sources = '<br>'.join(f"[{s}]({rows[s]['source']['url']}) `{rows[s]['source']['name_token']}`" for s in group['source_ids'])
        target_links = []
        for name in group['target_declarations']:
            owner = stats['target_catalog'][name]['file']
            if owner.startswith('.lake/packages/mathlib/'):
                pin = json.loads((root/'lake-manifest.json').read_text())
                rev = next(p['rev'] for p in pin['packages'] if p['name'] == 'mathlib')
                url = 'https://github.com/leanprover-community/mathlib4/blob/' + rev + '/' + owner.removeprefix('.lake/packages/mathlib/')
            else:
                url = owner if Path(owner).is_absolute() else '../../' + owner
            target_links.append(f'[`{name}`]({url})')
        reason = group['rationale']
        lines.append(f"| {sources} | {'<br>'.join(target_links)} | {len(group['source_ids'])} → {len(group['target_declarations'])} | {reason} |")
    lines += resource_section
    lines += ['', '## 合库意义与保真依据', '']
    for batch in stats['batches']:
        lines += [f"### {batch['unit_id']}", '', batch['meaning'], '', batch['preservation'], '',
                  f"实现提交：`{batch['target_commit']}`；状态：`{batch['status']}`。", '',
                  '证据：' + '、'.join(f'[{Path(e).name}]({Path(e).relative_to("experiment/optlib-merge").as_posix()})'
                                   for e in batch['evidence']), '']
    if stats['data_definition_effects']:
        lines += ['## 数据定义整理（已记录的批次，另于定理计数）','','| 单元 | 原定义数 | 新公共定义 | 既有公共定义 | 来源适配定义 | 数学对应 |','| --- | ---: | --- | --- | --- | --- |']
        for item in stats['data_definition_effects']:
            pub=', '.join('`'+t['declaration']+'`' for t in item['new_public_definitions']) or '—'
            existing=', '.join('`'+t['declaration']+'`' for t in item['existing_public_definitions']) or '—'
            adapter=', '.join('`'+t['declaration']+'`' for t in item['source_adapter_definitions']) or '—'
            lines.append(f"| {item['unit_id']} | {len(item['source_ids'])} | {pub} | {existing} | {adapter} | {item['meaning']} |")
        lines += ['','这里只统计明确登记的数据迁移批次；全部定义、class与instance仍由来源总账本追踪。','','']
    if stats['representation_effects']:
        lines += ['## 数据结构归一化（另于定理计数）','','| 来源 | 原data/Prop | 归一化data/Prop | 消去定义等式 | 完整恢复 | 状态 |','| --- | ---: | ---: | ---: | --- | --- |']
        for item in stats['representation_effects']:
            lines.append(f"| {item['source_id']} | {item['raw_data_fields']}/{item['raw_proof_fields']} | {item['normalized_data_fields']}/{item['normalized_proof_fields']} | {item['removed_definition_equalities']} | `{item['equivalence']}` | {item['status']} |")
            lines += ['',item['meaning'],'']
    lines += ['## 后续统一统计口径', '',
              '- 每批记录原结论 ID、公共接口完整限定名与文件、目标提交、归并/拆分理由和逐项恢复证据。',
              '- 原 theorem 和 lemma 都计入原结论；定义、实例、class 与 structure 保留在总账本中另计。',
              '- 多个来源共享一个目标只算一个目标；跨批次累计也去重。单个来源拆成多个目标必须完整列出，不以少计辅助引理制造压缩。',
              '- 一对一、多对一、一对多、多对多按来源—目标关联图的连通组分别计数。出现多对多关联、拆分或增加公共辅助定理时不直接给出总体压缩率；私有辅助证明与公开辅助定理分开报告。',
              '- 多对一参与原项数与减少入口数不同：2 条合成 1 条，是 1 组、2 条参与、减少 1 个入口。',
              '- 优先记录统一对象/假设、合理抽象和消费者复用；不设置减少 theorem 数的硬指标。必要拆分即使增加公共定理，也可以是有效整合。',
              '- 实现统计要求四项技术 gate；最终验收仍按五项来源 gate 和子单元验收计算，统计脚本不会提升任何状态。', '',
              '来源：[逐项账本](MERGE_LIST.md)、[入库单元](MERGE_UNITS.md)、[归并解释与接口分类](docs/merge-effects.json)、[可机读统计](docs/merge-statistics.json)。', '',
              '在仓库根目录运行 `python3 experiment/optlib-merge/tools/merge_list.py`，同时重生成三份清单。', '']
    REPORT.write_text('\n'.join(lines))
    return stats
