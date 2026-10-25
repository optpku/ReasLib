#!/usr/bin/env python3
"""Serial target verification and no-elision contracts; never promotes ledgers."""
import json
import re
import subprocess
import time
from check_calculation_add import ROOT, LOGS, sha, check

BASE = ROOT / 'experiment/optlib-merge'

def prepare_book_imports(paths):
    """Compile only the local Books import closure under its declared source root."""
    seen, records = set(), []
    cache_path = LOGS/'book-import-results.json'
    cache = json.loads(cache_path.read_text()) if cache_path.exists() else {}
    environment = {'manifest':sha(ROOT/'lake-manifest.json'),
        'core':{str(p.relative_to(ROOT)):sha(p) for p in (ROOT/'ReasLib').rglob('*.lean')}}
    def visit(module):
        path = ROOT/'Books'/(module.replace('.', '/')+'.lean')
        if not path.is_file() or module in seen:
            return
        seen.add(module)
        for dep in re.findall(r'^\s*(?:public\s+)?import\s+(\S+)',path.read_text(),re.M):
            visit(dep)
        dest = ROOT/'.lake/build/lib/lean'/(module.replace('.', '/')+'.olean')
        dest.parent.mkdir(parents=True,exist_ok=True)
        log = LOGS/('book-import-'+module+'.log')
        command = ['lake','env','lean','-DrelaxedAutoImplicit=false','-R','Books','-o',str(dest.relative_to(ROOT)),str(path.relative_to(ROOT))]
        dependencies = {dep:sha(ROOT/'Books'/(dep.replace('.', '/')+'.lean'))
            for dep in seen}
        cached = cache.get(module)
        if cached and cached['environment'] == environment and cached['dependencies'] == dependencies:
            rec = cached['record']
            if rec['sha256'] == sha(path) and rec['command'] == command and rec['exit_code'] == 0 and dest.exists() and sha(dest) == cached['olean_sha256'] and (ROOT/rec['log']).exists() and sha(ROOT/rec['log']) == rec['log_sha256']:
                records.append(rec)
                return
        start = time.monotonic()
        with log.open('w') as out:
            code = subprocess.call(command,cwd=ROOT,stdout=out,stderr=subprocess.STDOUT)
        record = {'path':str(path.relative_to(ROOT)),'sha256':sha(path),'command':command,'exit_code':code,'seconds':round(time.monotonic()-start,3),'log':str(log.relative_to(ROOT)),'log_sha256':sha(log)}
        records.append(record)
        print(record['path'],code,flush=True)
        if code: raise RuntimeError(log.read_text())
        cache[module] = {'environment':environment,'dependencies':dependencies,'record':record,'olean_sha256':sha(dest)}
        cache_path.write_text(json.dumps(cache,indent=2)+'\n')
    for path in paths:
        for module in re.findall(r'^\s*(?:public\s+)?import\s+(\S+)',(ROOT/path).read_text(),re.M): visit(module)
    return records

def main():
    assert subprocess.check_output(['git', 'branch', '--show-current'], cwd=ROOT, text=True).strip() == 'optlib-merge'
    plan = json.loads((BASE/'docs/batches/gd-plan.json').read_text())
    version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=ROOT, text=True).strip()
    assert 'version 4.30.0' in version
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    for p in manifest['packages']:
        assert subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT/'.lake/packages'/p['name'],text=True).strip() == p['rev']
    originals = []
    for name in ('calculation-source-4.13-contracts-full.json', 'lemmas-source-4.13-contracts.json', 'convexfunction-source-4.13-contracts.json','optimality-source-4.13-contracts.json','lsmooth-source-4.13-contracts.json','gd-source-4.13-contracts.json'):
        path = BASE/'docs/batches'/name
        data = json.loads(path.read_text())
        assert data['source_commit'] == plan['source_commit'] and '⋯' not in path.read_text()
        snapshot = BASE/'docs/contracts'/(data['source_path'].split('/')[-1]+'.txt')
        # Frozen contract snapshots include the source stem, not the extension twice.
        snapshot = BASE/'docs/contracts'/(data['source_path'].split('/')[-1].removesuffix('.lean')+'.source.lean.txt')
        assert data['source_sha256'] == sha(snapshot)
        originals += data['contracts']
    assert len(originals) == len({r['source_id'] for r in originals}) == 141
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
    certificates, mappings, contracts = [check('experiment/optlib-merge/tests/GDDataRecovery.lean',output=True)], [], {}
    data_declarations = []
    for label, filename, count in [('CalculationAdd','calculation-add-plan.json',8),
                                  ('CalculationSMul','calculation-smul-plan.json',7),
                                  ('CalculationCompletion','calculation-completion-plan.json',8),
                                  ('Lemmas','lemmas-plan.json',11),
                                  ('ConvexFunction','convex-function-plan.json',6),
                                  ('Optimality','optimality-plan.json',4),
                                  ('LSmooth','lsmooth-plan.json',6),
                                  ('GD','gd-plan.json',6)]:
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
        recovered = [m.get('recovery_name','OptlibRecovery.'+label+'.'+m['source_name']) for m in batch['mapping']]
        names = list(dict.fromkeys(public+recovered))
        if label == 'Optimality':
            names.append('OptlibRecovery.Optimality.descentDirection_iff')
        if label == 'GD':
            names += ['OptlibRecovery.GD.VariableData','OptlibRecovery.GD.FixedData',
                      'OptlibRecovery.GD.fixedToVariable_fields','OptlibRecovery.GD.smooth_of_field',
                      'OptlibRecovery.GD.VariableData.step_pos','OptlibRecovery.GD.FixedData.step_pos']
        text = (ROOT/recovery).read_text() + '\n'
        for option, value in [('universes','true'),('explicit','true'),('fullNames','true'),
                              ('maxSteps','1000000'),('deepTerms','true'),('proofs','true')]:
            text += f'set_option pp.{option} {value}\n'
        for name in names:
            text += f'#check @{name}\n#print axioms {name}\n'
        data_names = []
        if label == 'GD':
            data_names = ['OptlibRecovery.GD.'+n for n in ('GradientDescent','Gradient_Descent_fix_stepsize',
                'VariableData','FixedData','variableDataEquiv','fixedDataEquiv','fixedToVariable')]
            for name in data_names:
                text += f'#eval IO.println \"BEGIN_DATA_{name}\"\n#print {name}\n#eval IO.println \"END_DATA_{name}\"\n'
        audit = LOGS/(label.lower()+'-full-audit.lean')
        audit.write_text(text)
        record = check(str(audit.relative_to(ROOT)))
        certificates.append(record)
        output = (ROOT/record['log']).read_text()
        assert '⋯' not in output, label
        for name in data_names:
            match = re.search('BEGIN_DATA_'+re.escape(name)+r'\n(.*?)\nEND_DATA_'+re.escape(name),output,re.S)
            assert match,name
            data_declarations.append({'declaration':name,'body_display':match[1]})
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
                'recovery_declaration':m.get('recovery_name','OptlibRecovery.'+label+'.'+m['source_name']),
                'targets':m.get('targets',[{'declaration':m.get('target_name')}])})
    assert len(mappings) == len({m['source_id'] for m in mappings}) == 141
    assert {m['source_id'] for m in mappings} == {m['source_id'] for m in originals}
    assert len(contracts) == 239, len(contracts)
    book_paths = ('Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/Definition_5_1.lean',
          'Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_1.lean',
          'Books/Analysis2_Tao_2022/Chap06/section04_part3.lean',
          'Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Lemma_8_6.lean',
          'Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Definition_10_62.lean')
    book_imports = prepare_book_imports(book_paths)
    books = [check(p) for p in book_paths]
    legacy_source = ROOT/'experiment/full-books/recovery/F-0a873e59ebf68980751f7b3e.lean'
    legacy_precise = BASE/'tests/GDLegacyOrbitRecovery.lean'
    expected_legacy = legacy_source.read_text().replace('import Mathlib\n','-- The original Mathlib umbrella is covered by the precise imports below.\n',1)
    assert legacy_precise.read_text() == expected_legacy
    legacy = check(str(legacy_precise.relative_to(ROOT)))
    unchanged = []
    for p in ['ReasLib/Analysis/Calculus/Gradient.lean','ReasLib/Analysis/Optimization/GradientMethod.lean',
              'experiment/full-books/recovery/F-0a873e59ebf68980751f7b3e.lean','ReasLib/Analysis/Calculus/LSmooth.lean','lean-toolchain','lakefile.lean','lake-manifest.json',
              *json.loads((BASE/'docs/batches/calculation-completion-plan.json').read_text())['public_new'],
              'ReasLib/Analysis/Calculus/Gradient/Add.lean','ReasLib/Analysis/Calculus/Gradient/SMul.lean']:
        assert subprocess.check_output(['git','show',f"{plan['target_baseline']}:{p}"],cwd=ROOT) == (ROOT/p).read_bytes()
        unchanged.append({'path':p,'sha256':sha(ROOT/p)})
    result = {'schema_version':1,'source_commit':plan['source_commit'],
        'implementation_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        'lean_version':version,'manifest_sha256':sha(ROOT/'lake-manifest.json'),
        'core':core,'core_scope':{'total_current_records':len(core),'reused_exact_source_hashes':len(reused),
                                'recompiled_changed_modules_and_root':len(changed)},
        'certificate_checks':certificates,'book_import_closure':book_imports,'book_consumers':books,'source_mappings':mappings,
        'contracts_and_axioms':list(contracts.values()),'axiom_audits':len(contracts),
        'data_declarations':data_declarations,'legacy_orbit_contract':legacy,
        'recovered_source_candidates':141,'recovered_theorem_lemma_candidates':135,'recovered_instance_candidates':3,'recovered_definition_candidates':1,'recovered_class_candidates':2,
        'smoke_examples':56,'new_public_theorems_this_batch':3,'new_public_theorems_cumulative':71,
        'unchanged_main_interfaces_and_build_settings':unchanged,
        'regression_scope':'293 core/root records at exact source hashes; all 141 recovery declarations plus definition body and data equivalences; 56 examples; 5 selected Books and unchanged bare-@ legacy orbit certificate body with precise imports. Not all Books or remaining Optlib.',
        'source_contract_scope':'Original and target types exported without printer elision; independent semantic review recorded separately.',
        'local_only_no_push_without_explicit_user_authorization':True}
    (LOGS/'gd-results.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print(f'PASS: {len(core)} current core/root records; 141 recoveries (135 theorem/lemma + 3 instances + 1 definition + 2 classes); 56 examples; 239 axiom audits; 5 Books and legacy orbit contract.')

if __name__ == '__main__':
    main()
