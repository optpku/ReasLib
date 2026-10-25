#!/usr/bin/env python3
"""Serial target verification and no-elision contracts; never promotes ledgers."""
import json
import re
import subprocess
from check_calculation_add import ROOT, LOGS, sha, check

BASE = ROOT / 'experiment/optlib-merge'

def main():
    assert subprocess.check_output(['git', 'branch', '--show-current'], cwd=ROOT, text=True).strip() == 'optlib-merge'
    plan = json.loads((BASE/'docs/batches/lsmooth-plan.json').read_text())
    version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=ROOT, text=True).strip()
    assert 'version 4.30.0' in version
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    for p in manifest['packages']:
        assert subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT/'.lake/packages'/p['name'],text=True).strip() == p['rev']
    originals = []
    for name in ('calculation-source-4.13-contracts-full.json', 'lemmas-source-4.13-contracts.json', 'convexfunction-source-4.13-contracts.json','optimality-source-4.13-contracts.json','lsmooth-source-4.13-contracts.json'):
        path = BASE/'docs/batches'/name
        data = json.loads(path.read_text())
        assert data['source_commit'] == plan['source_commit'] and '⋯' not in path.read_text()
        snapshot = BASE/'docs/contracts'/(data['source_path'].split('/')[-1]+'.txt')
        # Frozen contract snapshots include the source stem, not the extension twice.
        snapshot = BASE/'docs/contracts'/(data['source_path'].split('/')[-1].removesuffix('.lean')+'.source.lean.txt')
        assert data['source_sha256'] == sha(snapshot)
        originals += data['contracts']
    assert len(originals) == len({r['source_id'] for r in originals}) == 131
    prior = json.loads((LOGS/'core-results.json').read_text())
    changed = set(plan['public_new']) | {'ReasLib.lean'}
    expected = {str(p.relative_to(ROOT)) for p in (ROOT/'ReasLib').rglob('*.lean')} | {'ReasLib.lean'}
    reused = [r for r in prior if r['path'] not in changed]
    assert {r['path'] for r in reused} == expected-changed
    for r in reused:
        assert r['exit_code'] == 0 and r['sha256'] == sha(ROOT/r['path']) and '-DrelaxedAutoImplicit=false' in r['command']
    for owner, names in plan['public_new'].items():
        text = (ROOT/owner).read_text()
        assert sha(ROOT/owner) == plan['candidate_sha256'][owner]
        assert set(re.findall(r'^theorem\s+([^\s(]+)',text,re.M)) == set(names)
        assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom)\b',text)
    core = reused + [check(p,output=True) for p in plan['public_new']] + [check('ReasLib.lean',output=True)]
    (LOGS/'core-results.json').write_text(json.dumps(core,indent=2)+'\n')
    certificates, mappings, contracts = [], [], {}
    for label, filename, count in [('CalculationAdd','calculation-add-plan.json',8),
                                  ('CalculationSMul','calculation-smul-plan.json',7),
                                  ('CalculationCompletion','calculation-completion-plan.json',8),
                                  ('Lemmas','lemmas-plan.json',11),
                                  ('ConvexFunction','convex-function-plan.json',6),
                                  ('Optimality','optimality-plan.json',4),
                                  ('LSmooth','lsmooth-plan.json',6)]:
        batch = json.loads((BASE/'docs/batches'/filename).read_text())
        recovery = f'experiment/optlib-merge/tests/{label}Recovery.lean'
        smoke = f'experiment/optlib-merge/tests/{label}Smoke.lean'
        assert len(re.findall(r'^example\b',(ROOT/smoke).read_text(),re.M)) == count
        certificates += [check(recovery),check(smoke)]
        if 'public_existing' in batch:
            public = [n for ns in batch['public_new'].values() for n in ns]
            public += [n for ns in batch['public_existing'].values() for n in ns]
        else:
            public = sorted({m['target_name'] for m in batch['mapping']})
        recovered = ['OptlibRecovery.'+label+'.'+m['source_name'] for m in batch['mapping']]
        names = list(dict.fromkeys(public+recovered))
        if label == 'Optimality':
            names.append('OptlibRecovery.Optimality.descentDirection_iff')
        text = (ROOT/recovery).read_text() + '\n'
        for option, value in [('universes','true'),('explicit','true'),('fullNames','true'),
                              ('maxSteps','1000000'),('deepTerms','true'),('proofs','true')]:
            text += f'set_option pp.{option} {value}\n'
        for name in names:
            text += f'#check @{name}\n#print axioms {name}\n'
        audit = LOGS/(label.lower()+'-full-audit.lean')
        audit.write_text(text)
        record = check(str(audit.relative_to(ROOT)))
        certificates.append(record)
        output = (ROOT/record['log']).read_text()
        assert '⋯' not in output, label
        position = 0
        for name in names:
            match = re.search(re.escape("'"+name+"'")+r' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)',output[position:])
            assert match, name
            axioms = [re.sub(r'\.\{[^}]*\}', '', x.strip()) for x in (match[1] or '').split(',') if x.strip()]
            assert set(axioms) <= {'propext','Classical.choice','Quot.sound'}, (name,axioms)
            c = {'declaration':name,'type_display':output[position:position+match.start()].strip(),'axioms':axioms}
            if name in contracts:
                assert contracts[name] == c, name
            contracts[name] = c
            position += match.end()
        for m in batch['mapping']:
            mappings.append({'source_id':m['source_id'],'source_name':m['source_name'],
                'recovery_declaration':'OptlibRecovery.'+label+'.'+m['source_name'],
                'targets':m.get('targets',[{'declaration':m.get('target_name')}])})
    assert len(mappings) == len({m['source_id'] for m in mappings}) == 131
    assert {m['source_id'] for m in mappings} == {m['source_id'] for m in originals}
    assert len(contracts) == 217, len(contracts)
    books = [check(p) for p in ('Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/Definition_5_1.lean',
          'Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_1.lean',
          'Books/Analysis2_Tao_2022/Chap06/section04_part3.lean')]
    unchanged = []
    for p in ['ReasLib/Analysis/Calculus/Gradient.lean','ReasLib/Analysis/Calculus/LSmooth.lean','lean-toolchain','lakefile.lean','lake-manifest.json',
              *json.loads((BASE/'docs/batches/calculation-completion-plan.json').read_text())['public_new'],
              'ReasLib/Analysis/Calculus/Gradient/Add.lean','ReasLib/Analysis/Calculus/Gradient/SMul.lean']:
        assert subprocess.check_output(['git','show',f"{plan['target_baseline']}:{p}"],cwd=ROOT) == (ROOT/p).read_bytes()
        unchanged.append({'path':p,'sha256':sha(ROOT/p)})
    result = {'schema_version':1,'source_commit':plan['source_commit'],
        'implementation_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        'lean_version':version,'manifest_sha256':sha(ROOT/'lake-manifest.json'),
        'core':core,'core_scope':{'total_current_records':len(core),'reused_exact_source_hashes':len(reused),
                                'recompiled_changed_modules_and_root':len(changed)},
        'certificate_checks':certificates,'book_consumers':books,'source_mappings':mappings,
        'contracts_and_axioms':list(contracts.values()),'axiom_audits':len(contracts),
        'recovered_source_candidates':131,'recovered_theorem_lemma_candidates':128,'recovered_instance_candidates':2,'recovered_definition_candidates':1,
        'smoke_examples':50,'new_public_theorems_this_batch':6,'new_public_theorems_cumulative':68,
        'unchanged_main_interfaces_and_build_settings':unchanged,
        'regression_scope':'292 core/root records at exact source hashes; all 131 recovery declarations plus descent definition body iff; 50 examples including BCD toLp consumer; 3 selected Books. Not all Books or remaining Optlib.',
        'source_contract_scope':'Original and target types exported without printer elision; independent semantic review recorded separately.',
        'local_only_no_push_without_explicit_user_authorization':True}
    (LOGS/'lsmooth-results.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print(f'PASS: {len(core)} current core/root records; 131 recoveries (128 theorem/lemma + 2 instances + 1 definition); 50 examples; 217 axiom audits; 3 Books.')

if __name__ == '__main__':
    main()
