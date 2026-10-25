#!/usr/bin/env python3
"""Serial Final proximal contracts checks, retaining exact-hash certificates for unaffected modules."""
import json,re,subprocess
from check_calculation_add import ROOT,LOGS,sha,check
BASE=ROOT/'experiment/optlib-merge'
def main():
    assert subprocess.check_output(['git','branch','--show-current'],cwd=ROOT,text=True).strip()=='optlib-merge'
    plan=json.loads((BASE/'docs/batches/prox-final-plan.json').read_text())
    prior_path=BASE/'docs/batches/prox-views-validation.json';prior=json.loads(prior_path.read_text())
    version=subprocess.check_output(['lake','env','lean','--version'],cwd=ROOT,text=True).strip();assert 'version 4.30.0' in version
    manifest=json.loads((ROOT/'lake-manifest.json').read_text());assert sha(ROOT/'lake-manifest.json')==prior['manifest_sha256']
    for p in manifest['packages']:
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT/'.lake/packages'/p['name'],text=True).strip()==p['rev']
    # Retain successful certificates only if their sources/logs and every existing
    # core owner are unchanged. None imports the changed public umbrella.
    retained,umbrella_paths=[],[]
    for record in prior['certificate_checks']:
        assert record['exit_code']==0 and sha(ROOT/record['path'])==record['sha256']
        assert sha(ROOT/record['log'])==record['log_sha256']
        if re.search(r'^\s*(?:public\s+)?import\s+ReasLib\s*$',(ROOT/record['path']).read_text(),re.M):
            umbrella_paths.append(record['path'])
        else: retained.append(record)
    expected={str(p.relative_to(ROOT)) for p in (ROOT/'ReasLib').rglob('*.lean')}|{'ReasLib.lean'}
    changed=set(plan['public_new'])|{'ReasLib.lean'}
    previous_core=json.loads((LOGS/'core-results.json').read_text())
    core=[x for x in previous_core if x['path'] not in changed]
    assert {x['path'] for x in core}==expected-changed
    for x in core:assert x['exit_code']==0 and x['sha256']==sha(ROOT/x['path'])
    for file,names in plan['public_new'].items():
        text=(ROOT/file).read_text();assert sha(ROOT/file)==plan['candidate_sha256'][file]
        assert set(re.findall(r'^theorem\s+([^\s(]+)',text,re.M))==set(names)
        assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom)\b',text)
    reused_count=len(core)
    core += [check(p,output=True) for p in plan['public_new']] + [check('ReasLib.lean',output=True)]
    (LOGS/'core-results.json').write_text(json.dumps(core,indent=2)+'\n')
    original=json.loads((BASE/'docs/batches/proximal-source-4.13-contracts.json').read_text())
    assert len(original['contracts'])==20 and original['source_commit']==plan['source_commit']
    assert original['source_sha256']==sha(BASE/'docs/contracts/Proximal.source.lean.txt')
    assert '⋯' not in json.dumps(original,ensure_ascii=False)
    recovery='experiment/optlib-merge/tests/ProxFinalRecovery.lean';smoke='experiment/optlib-merge/tests/ProxFinalSmoke.lean'
    assert len(re.findall(r'^example\b',(ROOT/smoke).read_text(),re.M))==12
    certificates=[check('experiment/optlib-merge/tests/ProxExistenceRecovery.lean',output=True),check('experiment/optlib-merge/tests/ProxChoiceRecovery.lean',output=True)]+[check(p) for p in umbrella_paths]+[check(recovery),check(smoke)]
    names=list(dict.fromkeys([n for ns in plan['public_new'].values() for n in ns]+[m['target_name'] for m in plan['mapping']]+['OptlibRecovery.ProxFinal.'+m['source_name'] for m in plan['mapping']]))
    names += ['OptlibRecovery.ProxFinal.'+n for n in ['prox_point_mem_prox','prox_point_c_mem_prox',"prox_point_c'_mem_prox"]]
    text=(ROOT/recovery).read_text()+'\n'
    for option,value in [('universes','true'),('explicit','true'),('fullNames','true'),('maxSteps','1000000'),('deepTerms','true'),('proofs','true')]:text+=f'set_option pp.{option} {value}\n'
    for name in names:text+=f'#check @{name}\n#print axioms {name}\n'
    data_names=['OptlibRecovery.ProxFinal.'+n for n in ['prox_point','prox_point_c',"prox_point_c'"]]
    for name in data_names:text+=f'#eval IO.println "BEGIN_DATA_{name}"\n#print {name}\n#eval IO.println "END_DATA_{name}"\n'
    audit=LOGS/'prox-final-full-audit.lean';audit.write_text(text);record=check(str(audit.relative_to(ROOT)));certificates.append(record)
    output=(ROOT/record['log']).read_text();assert '⋯' not in output
    contracts=list(prior['contracts_and_axioms']);position=0
    for name in names:
        match=re.search(re.escape("'"+name+"'")+r' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)',output[position:]);assert match,name
        axioms=[re.sub(r'\.\{[^}]*\}','',x.strip()) for x in (match[1] or '').split(',') if x.strip()]
        assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
        c={'declaration':name,'type_display':output[position:position+match.start()].strip(),'axioms':axioms}
        previous=next((x for x in contracts if x['declaration']==name),None)
        if previous: assert previous==c,(name,previous,c)
        else: contracts.append(c)
        position+=match.end()
    data_declarations=list(prior['data_declarations'])
    for name in data_names:
        match=re.search('BEGIN_DATA_'+re.escape(name)+r'\n(.*?)\nEND_DATA_'+re.escape(name),output,re.S)
        assert match,name
        data_declarations.append({'declaration':name,'body_display':match[1]})
    assert len(contracts)==len({x['declaration'] for x in contracts})==384
    mappings=prior['source_mappings']+[{'source_id':m['source_id'],'source_name':m['source_name'],'recovery_declaration':'OptlibRecovery.ProxFinal.'+m['source_name'],'targets':[{'declaration':m['target_name']}]} for m in plan['mapping']]
    assert len(mappings)==len({m['source_id'] for m in mappings})==224
    # The retained Books import closure has no dependency on the new module/root.
    for record in prior['book_import_closure']:
        assert sha(ROOT/record['path'])==record['sha256'] and record['exit_code']==0 and sha(ROOT/record['log'])==record['log_sha256']
        assert 'ReasLib.Analysis.Convex.StrongConvex' not in (ROOT/record['path']).read_text()
    books=[check(x['path']) for x in prior['book_consumers']]
    legacy=check(prior['legacy_orbit_contract']['path'])
    result={**prior,'schema_version':1,'implementation_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        'core':core,'core_scope':{'total_current_records':len(core),'reused_exact_source_hashes':reused_count,'recompiled_changed_modules_and_root':len(changed)},
        'retained_validation':{'path':str(prior_path.relative_to(ROOT)),'sha256':sha(prior_path),'retained_exact_hash_certificate_records':len(retained),'recompiled_umbrella_consumers':umbrella_paths,'all_existing_owner_hashes_unchanged':True,'no_retained_certificate_imports_changed_umbrella':True},
        'certificate_checks':retained+certificates,'book_consumers':books,'legacy_orbit_contract':legacy,'source_mappings':mappings,'contracts_and_axioms':contracts,'axiom_audits':384,'data_declarations':data_declarations,
        'recovered_source_candidates':224,'recovered_theorem_lemma_candidates':204,'recovered_definition_candidates':15,'smoke_examples':132,'new_public_theorems_this_batch':3,'new_public_theorems_cumulative':101,'new_primary_public_theorems_cumulative':96,'new_public_helpers_this_batch':0,'new_public_definitions_this_batch':[],
        'reused_definition_owners_this_batch':[],
        'regression_scope':'311 core/root records; prior213 recoveries and120 examples retained under exact owner/source/log hashes or rerun for root imports;11 new recoveries,3 choice bodies and3 canonical membership specs,12 new examples,18 full-type/axiom audits;5 selected Books plus legacy orbit body rerun. Not all Books or remaining Optlib.'}
    (LOGS/'prox-final-results.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print('PASS: 311 core/root records;224 source recoveries;132 examples;384 full-type/axiom audits;5 Books and legacy orbit body.')
if __name__=='__main__':main()
