#!/usr/bin/env python3
"""Check actual ledger counts and guard against misleading consolidation metrics.

Read-only. Does not compile Lean, edit records, or promote acceptance states.
"""
from copy import deepcopy
import json
from pathlib import Path
import re

import merge_list
import merge_statistics as stats


def main():
    root = merge_list.ROOT
    base = root / 'experiment/optlib-merge'
    ledger = json.loads(merge_list.LEDGER.read_text())
    inventory = json.loads(merge_list.INVENTORY.read_text())
    plan = json.loads(merge_list.UNITS.read_text())
    merge_list.validate(ledger, inventory)
    merge_list.validate_units(plan, ledger)
    actual = stats.build(ledger, plan, root)
    assert json.loads(stats.DATA.read_text()) == actual, 'Regenerate statistics from the ledger'
    original = [r for r in ledger['entries'] if r['source']['kind'] in ('theorem', 'lemma')]
    covered = [r for r in original if stats.implemented(r)]
    resource_ids = {sid for b in actual.get('source_resource_effects',[]) for sid in b['source_ids']}
    public_covered = [r for r in covered if r['id'] not in resource_ids]
    names = {n for r in public_covered for n in r['target']['declarations']}
    assert actual['implementation'].get('public_mapped_source_theorems',len(covered)) == len(public_covered)
    assert actual['implementation'].get('source_resource_theorems',0) == len(resource_ids)
    assert actual['baseline']['source_theorems_and_lemmas'] == len(original)
    assert actual['implementation']['source_theorems'] == len(covered)
    assert actual['implementation']['distinct_public_source_interfaces'] == len(names)
    assert actual['not_implemented_source_theorems'] == len(original) - len(covered)
    assert actual['final_acceptance']['source_theorems'] == sum(r['status'] == 'merged' for r in original)

    def row(sid, *declarations):
        return {'id': sid, 'target': {'declarations': list(declarations)}}

    def target(role='source_interface', origin='new_public'):
        return {'role': role, 'origin': origin}

    # Two independent source facts share one target, counted once.
    paired = stats.metrics([row('A', 'X'), row('B', 'X')], {'X': target()})
    assert paired['many_to_one_groups'] == 1
    assert paired['sources_in_many_to_one_groups'] == 2
    assert paired['extra_source_entrypoints_consolidated'] == 1
    assert paired['new_public_theorems_including_helpers'] == 1
    assert paired['interface_reduction_percent'] == 50
    # A split is not a reduction; public helpers are additional API cost.
    split = stats.metrics([row('A', 'X', 'Y')], {'X': target(), 'Y': target(), 'Z': target('public_helper')})
    assert split['one_to_many_groups'] == 1
    assert split['interface_reduction_percent'] is None
    assert split['new_public_theorems_including_helpers'] == 3
    helper = stats.metrics([row('A', 'X'), row('B', 'X')], {'X': target(), 'Y': target('public_helper')})
    assert helper['new_public_theorems_including_helpers'] == 2
    assert helper['interface_reduction_percent'] is None
    # Overlapping target sets form one many-to-many component, not two reductions.
    mixed = stats.metrics([row('A', 'X', 'Y'), row('B', 'Y')], {'X': target(), 'Y': target()})
    assert mixed['many_to_many_groups'] == 1 and mixed['many_to_one_groups'] == 0
    assert mixed['interface_reduction_percent'] is None
    # Existing final APIs reduce new declarations, but remain real target interfaces.
    reuse = stats.metrics([row('A', 'X')], {'X': target(origin='existing_public')})
    assert reuse['existing_public_interfaces_reused'] == 1
    assert reuse['new_public_theorems_including_helpers'] == 0
    # Cross-batch reuse must form a global component rather than duplicate targets.
    combined = stats.metrics([row('A', 'X'), row('B', 'X')], {'X': target()})
    assert combined['many_to_one_groups'] == 1 and combined['distinct_public_source_interfaces'] == 1
    if actual['implementation']['source_theorems'] == 98:
        m = actual['implementation']
        assert (m['distinct_public_source_interfaces'], m['new_public_source_interfaces'], m['existing_public_interfaces_reused']) == (69,56,13)
        assert (m['many_to_one_groups'], m['sources_in_many_to_one_groups'], m['extra_source_entrypoints_consolidated']) == (21,49,28)
        assert any(g['source_ids'] == ['OPTLIB-0571','OPTLIB-0628'] for g in m['groups'])
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 56
    if actual['implementation']['source_theorems'] == 114:
        m = actual['implementation']
        assert (m['distinct_public_source_interfaces'], m['new_public_source_interfaces'], m['existing_public_interfaces_reused']) == (75,61,14)
        assert (m['many_to_one_groups'], m['sources_in_many_to_one_groups'], m['extra_source_entrypoints_consolidated']) == (26,64,38)
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 61
    if actual['implementation']['source_theorems'] == 118:
        m = actual['implementation']
        assert (m['distinct_public_source_interfaces'], m['new_public_source_interfaces'], m['existing_public_interfaces_reused']) == (77,62,15)
        assert (m['many_to_one_groups'], m['sources_in_many_to_one_groups'], m['extra_source_entrypoints_consolidated']) == (28,68,40)
    if actual['implementation']['source_theorems'] == 128:
        m = actual['implementation']
        assert (m['distinct_public_source_interfaces'], m['new_public_source_interfaces'], m['existing_public_interfaces_reused']) == (83,68,15)
        assert (m['many_to_one_groups'], m['sources_in_many_to_one_groups'], m['extra_source_entrypoints_consolidated'],m['many_to_many_groups']) == (29,70,41,2)
    if actual['implementation']['source_theorems'] == 135:
        m = actual['implementation']
        assert (m['distinct_public_source_interfaces'], m['new_public_source_interfaces'], m['existing_public_interfaces_reused']) == (87,71,16)
        assert (m['many_to_one_groups'],m['sources_in_many_to_one_groups'],m['extra_source_entrypoints_consolidated'],m['many_to_many_groups']) == (30,74,44,2)
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 71
    # A proof-helper membership is not a second primary effect action.
    assert stats.primary_source_ids({'source_ids':['A']}, {'id':'U','source_ids':['A','B']}) == ['A']
    for invalid in (['C'], ['A','A']):
        try:
            stats.primary_source_ids({'source_ids':invalid},{'id':'U','source_ids':['A','B']})
        except ValueError:
            pass
        else:
            raise AssertionError('Invalid primary-source filter accepted')
    from unittest.mock import patch
    original_read = Path.read_text
    catalog = json.loads(stats.CATALOG.read_text())
    bad_catalog = deepcopy(catalog)
    bad_catalog['batches'].append(deepcopy(catalog['batches'][0]))
    with patch.object(Path, 'read_text', lambda self,*a,**kw: json.dumps(bad_catalog) if self == stats.CATALOG else original_read(self,*a,**kw)):
        try:
            stats.build(ledger,plan,root)
        except ValueError as error:
            assert 'duplicate primary source-effect action' in str(error)
        else:
            raise AssertionError('Duplicate primary effect accepted')
    if actual['implementation']['source_theorems'] == 143:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (92,74,18)
        assert (m['existing_public_theorem_interfaces_reused'],m['existing_public_definition_interfaces_reused']) == (17,1)
        assert (m['many_to_one_groups'],m['many_to_one_theorem_groups'],m['many_to_one_definition_reuse_groups'],m['extra_source_entrypoints_into_theorems']) == (32,31,1,46)
        assert (m['sources_in_many_to_one_groups'],m['one_to_one_groups'],m['many_to_many_groups']) == (79,56,2)
    definition_reuse=stats.metrics([row('A','D'),row('B','D')],{'D':{**target(origin='existing_public'),'declaration_kind':'definition'}})
    assert definition_reuse['existing_public_definition_interfaces_reused']==1
    assert definition_reuse['existing_public_theorem_interfaces_reused']==0
    assert definition_reuse['many_to_one_definition_reuse_groups']==1
    assert definition_reuse['many_to_one_theorem_groups']==0
    assert definition_reuse['extra_source_entrypoints_into_theorems']==0
    if actual['implementation']['source_theorems'] == 146:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (94,76,18)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (1,77)
        assert (m['many_to_one_groups'],m['many_to_one_theorem_groups'],m['many_to_one_definition_reuse_groups'],m['extra_source_entrypoints_into_theorems']) == (32,31,1,47)
        assert (m['sources_in_many_to_one_groups'],m['one_to_one_groups'],m['many_to_many_groups']) == (80,58,2)
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 77
    if actual['implementation']['source_theorems'] == 150:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (98,79,19)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (3,82)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['many_to_many_groups']) == (32,62,2)
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 82
        data=actual['data_definition_effects']
        assert sum(len(x['source_ids']) for x in data)==5
        assert sum(len(x['public_definitions']) for x in data)==1
        assert sum(len(x['source_adapter_definitions']) for x in data)==1
    # Helper-only owner modules must be checked against their implementation commit.
    helper_owners={t['file'] for a in catalog['batches'] for t in a['targets'] if t['role']=='public_helper'}
    source_owners={t['file'] for a in catalog['batches'] for t in a['targets'] if t['role']=='source_interface'}
    for relative in sorted(helper_owners-source_owners):
        owner=root/relative
        # A real file mutation changes both text and bytes. The owner-revision
        # validator checks byte hashes before the historical text transport.
        original_bytes = Path.read_bytes
        with patch.object(Path,'read_text',lambda self,*a,**kw: original_read(self,*a,**kw)+'\n' if self==owner else original_read(self,*a,**kw)), patch.object(Path,'read_bytes',lambda self,*a,**kw: original_bytes(self,*a,**kw)+b'\n' if self==owner else original_bytes(self,*a,**kw)):
            try:
                stats.build(ledger,plan,root)
            except ValueError as error:
                message = str(error)
                assert (message.startswith(relative+': implementation changed') or
                        message == 'Consumer dependency context changed: '+relative or
                        message == 'Current revision file changed: '+relative or
                        message == 'Current Lean inventory differs from validated revision'), message
            else:
                raise AssertionError('Changed helper-only owner accepted')
    if catalog.get('data_batches'):
        duplicate=deepcopy(catalog)
        duplicate['data_batches'].append(deepcopy(duplicate['data_batches'][0]))
        with patch.object(Path,'read_text',lambda self,*a,**kw: json.dumps(duplicate) if self==stats.CATALOG else original_read(self,*a,**kw)):
            try:
                stats.build(ledger,plan,root)
            except ValueError as error:
                assert 'duplicate definition effects' in str(error)
            else:
                raise AssertionError('Duplicate source definition counted')
    if actual['implementation']['source_theorems'] == 166:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (104,83,21)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (3,86)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['many_to_many_groups']) == (37,63,2)
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 86
        data=actual['data_definition_effects']
        assert sum(len(x['source_ids']) for x in data)==9
        assert sum(len(x['new_public_definitions']) for x in data)==2
        assert sum(len(x['existing_public_definitions']) for x in data)==1
        assert sum(len(x['source_adapter_definitions']) for x in data)==1
    if actual['implementation']['source_theorems'] == 180:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (112,89,23)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (3,92)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['many_to_many_groups']) == (40,68,2)
        assert m['extra_source_entrypoints_into_theorems']==62
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 92
    if actual['implementation']['source_theorems'] == 187:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (118,92,26)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (4,96)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['many_to_many_groups']) == (41,73,2)
        assert m['extra_source_entrypoints_into_theorems']==63
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 96
    if actual['implementation']['source_theorems'] == 189:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (119,93,26)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (4,97)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['many_to_many_groups']) == (42,73,2)
        assert m['extra_source_entrypoints_into_theorems']==64
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 97
    if actual['implementation']['source_theorems'] == 196:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (123,93,30)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (5,98)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['one_to_many_groups'],m['many_to_many_groups']) == (45,72,1,2)
        assert m['extra_source_entrypoints_into_theorems']==68
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 98
        assert any(g['source_ids']==['OPTLIB-0488','OPTLIB-0719'] for g in m['groups'])
        assert any(g['source_ids']==['OPTLIB-0499','OPTLIB-0501','OPTLIB-0721'] for g in m['groups'])
    if actual['implementation']['source_theorems'] == 204:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (127,96,31)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (5,101)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['many_to_many_groups']) == (49,72,2)
        assert m['extra_source_entrypoints_into_theorems']==72
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 101
    if actual['implementation']['source_theorems'] == 206:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (129,97,32)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (5,102)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['one_to_many_groups'],m['many_to_many_groups']) == (49,74,1,2)
        assert m['extra_source_entrypoints_into_theorems']==72
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 102
    if actual['implementation']['source_theorems'] == 207:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (130,98,32)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (6,104)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['one_to_many_groups'],m['many_to_many_groups']) == (49,75,1,2)
        assert m['extra_source_entrypoints_into_theorems']==72
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 104
    if actual['implementation']['source_theorems'] == 209:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (132,100,32)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (6,106)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['one_to_many_groups'],m['many_to_many_groups']) == (49,77,1,2)
        assert m['extra_source_entrypoints_into_theorems']==72
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 106
    if actual['implementation']['source_theorems'] == 211:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (133,101,32)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (8,109)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['one_to_many_groups'],m['many_to_many_groups']) == (50,77,1,2)
        assert m['extra_source_entrypoints_into_theorems']==73
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 109
    if actual['implementation']['source_theorems'] == 213:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (134,102,32)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (9,111)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['one_to_many_groups'],m['many_to_many_groups']) == (51,77,1,2)
        assert m['extra_source_entrypoints_into_theorems']==74
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 111
    if actual['implementation']['source_theorems'] == 221:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (140,102,38)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (9,111)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['one_to_many_groups'],m['many_to_many_groups']) == (53,81,1,2)
        assert m['extra_source_entrypoints_into_theorems']==76
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 111
    if actual['implementation']['source_theorems'] == 227:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (145,102,43)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (9,111)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['one_to_many_groups'],m['many_to_many_groups']) == (54,85,1,2)
        assert m['extra_source_entrypoints_into_theorems']==77
        assert sum(b['metrics']['new_public_theorems_introduced_in_batch'] for b in actual['batches']) == 111
    if actual['implementation']['source_theorems'] == 232:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (147,103,44)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (9,112)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['one_to_many_groups'],m['many_to_many_groups']) == (56,85,0,3)
        assert m['extra_source_entrypoints_into_theorems']==79
    if actual['implementation']['source_theorems'] == 234:
        m=actual['implementation']
        assert (m['distinct_public_source_interfaces'],m['new_public_source_interfaces'],m['existing_public_interfaces_reused']) == (148,103,45)
        assert (m['new_public_helpers'],m['new_public_theorems_including_helpers']) == (9,112)
        assert (m['many_to_one_groups'],m['one_to_one_groups'],m['one_to_many_groups'],m['many_to_many_groups']) == (57,85,0,3)
        assert m['extra_source_entrypoints_into_theorems']==80
        rep=actual['representation_effects']
        assert len(rep)==1 and rep[0]['source_id']=='OPTLIB-0318'
        assert (rep[0]['raw_fields'],rep[0]['normalized_fields'],rep[0]['removed_definition_equalities']) == (17,7,5)
    if covered:
        incomplete = deepcopy(covered[0])
        incomplete['verification']['source_recovery']['status'] = 'pending'
        assert not stats.implemented(incomplete)
    pending = next((r for r in original if r['status'] == 'pending'), None)
    if pending:
        bad = deepcopy(ledger)
        row = next(r for r in bad['entries'] if r['id'] == pending['id'])
        row['status'] = 'verifying'
        for gate in stats.IMPLEMENTATION_GATES:
            row['verification'][gate]['status'] = 'passed'
        try:
            stats.build(bad, plan, root)
        except ValueError as error:
            assert 'Annotate all implemented theorem effects' in str(error)
        else:
            raise AssertionError('Unannotated implementation counted')
    for relative in ('README.md', 'MERGE_LIST.md', 'MERGE_UNITS.md', 'MERGE_STATISTICS.md',
                     'docs/DECOMPOSITION.zh-CN.md', 'docs/batches/PROGRESS_2026-10-21.zh-CN.md'):
        path = base / relative
        for link in re.findall(r'\]\(([^)]+)\)', path.read_text()):
            if '://' not in link and not link.startswith('#'):
                assert (path.parent / link.split('#')[0]).exists(), (relative, link)
    print(json.dumps({'result': 'passed', 'baseline_theorems_and_lemmas': len(original),
                      'implemented_sources': len(covered), 'public_target_interfaces': len(names),
                      'checks': ['ledger_and_units', 'generated_statistics', 'deduplication', 'split',
                                 'public_helpers', 'many_to_many', 'existing_reuse',
                                 'incomplete_recovery', 'unannotated_implementation', 'local_links']}, ensure_ascii=False))


if __name__ == '__main__':
    main()
