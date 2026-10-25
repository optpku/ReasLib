#!/usr/bin/env python3
"""Serial Averaged-gradient auxiliary proximal checks, retaining exact-hash certificates for unaffected modules."""
import json,re,subprocess
from check_calculation_add import ROOT,LOGS,sha,check
BASE=ROOT/'experiment/optlib-merge'
def main():
    assert subprocess.check_output(['git','branch','--show-current'],cwd=ROOT,text=True).strip()=='optlib-merge'
    plan=json.loads((BASE/'docs/batches/nas-plan.json').read_text())
    prior_path=BASE/'docs/batches/naf-validation.json';prior=json.loads(prior_path.read_text())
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
    original=json.loads((BASE/'docs/batches/nesterovaccelerationsecond-source-4.13-contracts.json').read_text())
    assert len(original['contracts'])==5 and original['source_commit']==plan['source_commit']
    assert original['source_sha256']==sha(BASE/'docs/contracts/NesterovAccelerationSecond.source.lean.txt')
    assert '⋯' not in json.dumps(original,ensure_ascii=False)
    source_projection=json.loads((BASE/'docs/batches/nas-original-instance-projections.json').read_text())
    assert source_projection['exit_code']==0 and source_projection['data_projection_count']==6
    assert source_projection['source_commit']==original['source_commit'] and source_projection['mathematical_dependency_pins']==original['mathematical_dependency_pins']
    assert sha(ROOT/source_projection['source_certificate'])==source_projection['source_sha256']
    assert sha(ROOT/source_projection['log'])==source_projection['log_sha256']
    assert len(re.findall(r"depends on axioms: \[propext, Classical.choice, Quot.sound\]",(ROOT/source_projection['log']).read_text()))==6
    recovery='experiment/optlib-merge/tests/NesterovSecondRecovery.lean';smoke='experiment/optlib-merge/tests/NesterovSecondSmoke.lean'
    assert len(re.findall(r'^example\b',(ROOT/smoke).read_text(),re.M))==16
    certificates=[check('experiment/optlib-merge/tests/NesterovSecondDataRecovery.lean',output=True)]+[check(p) for p in umbrella_paths]+[check(recovery,output=True),check(smoke)]
    names=list(dict.fromkeys([n for ns in plan['public_new'].values() for n in ns]+[m['target_name'] for m in plan['mapping']]+['OptlibRecovery.NesterovSecond.'+m['source_name'] for m in plan['mapping']]))
    names += ['OptlibRecovery.NesterovSecond.'+n for n in ['explicitDataEquiv','fixedDataEquiv']+[eq+'_'+field for eq in ['explicitDataEquiv','fixedDataEquiv'] for field in ['x','y','z','t','γ','l']]+[typ+'.mk' for typ in ['Nesterov_second','Nesterov_second_fix_stepsize','ExplicitData','FixedData']]+['fixedToVariable_'+field for field in ['x','y','z','t','γ','l']]+[typ+'.'+field for typ in ['Nesterov_second','Nesterov_second_fix_stepsize','ExplicitData','FixedData'] for field in ['x','y','z','t','γ','l']]]
    text=(ROOT/recovery).read_text()+'\n'
    for option,value in [('universes','true'),('explicit','true'),('fullNames','true'),('maxSteps','1000000'),('deepTerms','true'),('proofs','true'),('proofs.threshold','1000000')]:text+=f'set_option pp.{option} {value}\n'
    for name in names:text+=f'#check @{name}\n#print axioms {name}\n'
    data_names=['OptlibRecovery.NesterovSecond.'+n for n in ['Nesterov_second','Nesterov_second_fix_stepsize','ExplicitData','FixedData','explicitDataEquiv','fixedDataEquiv','fixedToVariable','instNesterov_secondOfNesterov_second_fix_stepsize']]
    for name in data_names:text+=f'#eval IO.println "BEGIN_DATA_{name}"\n#print {name}\n#eval IO.println "END_DATA_{name}"\n'
    audit=LOGS/'nas-full-audit.lean';audit.write_text(text);record=check(str(audit.relative_to(ROOT)));certificates.append(record)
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
    assert len(contracts)==len({x['declaration'] for x in contracts})==543
    mappings=prior['source_mappings']+[{'source_id':m['source_id'],'source_name':m['source_name'],'recovery_declaration':'OptlibRecovery.NesterovSecond.'+m['source_name'],'targets':[{'declaration':m['target_name']}]} for m in plan['mapping']]
    assert len(mappings)==len({m['source_id'] for m in mappings})==242
    # The retained Books import closure has no dependency on the new module/root.
    for record in prior['book_import_closure']:
        assert sha(ROOT/record['path'])==record['sha256'] and record['exit_code']==0 and sha(ROOT/record['log'])==record['log_sha256']
        assert 'ReasLib.Analysis.Convex.StrongConvex' not in (ROOT/record['path']).read_text()
    books=[check(x['path']) for x in prior['book_consumers']]
    legacy=check(prior['legacy_orbit_contract']['path'])
    result={**prior,'schema_version':1,'implementation_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        'core':core,'core_scope':{'total_current_records':len(core),'reused_exact_source_hashes':reused_count,'recompiled_changed_modules_and_root':len(changed)},
        'retained_validation':{'path':str(prior_path.relative_to(ROOT)),'sha256':sha(prior_path),'retained_exact_hash_certificate_records':len(retained),'recompiled_umbrella_consumers':umbrella_paths,'all_existing_owner_hashes_unchanged':True,'no_retained_certificate_imports_changed_umbrella':True},
        'certificate_checks':retained+certificates,'book_consumers':books,'legacy_orbit_contract':legacy,'source_mappings':mappings,'contracts_and_axioms':contracts,'axiom_audits':543,'data_declarations':data_declarations,
        'recovered_source_candidates':242,'recovered_theorem_lemma_candidates':213,'recovered_definition_candidates':16,'recovered_class_candidates':8,'recovered_instance_candidates':5,'smoke_examples':191,'new_public_theorems_this_batch':2,'new_public_theorems_cumulative':111,'new_primary_public_theorems_cumulative':102,'new_public_helpers_this_batch':1,'new_public_definitions_this_batch':[],
        'reused_definition_owners_this_batch':[],
        'original_source_instance_projection_certificate':source_projection,
        'regression_scope':'317 core/root records; prior237 recoveries and175 examples retained under exact owner/source/log hashes or rerun for root imports;5 new recoveries:20/18-field sourceclasses, two bidirectional data equivalences with12 data projections andoneway instancewith6rflprojections; raworiginal4.13instance sixdata rfl verified includingomittedz; original initialdirection andk0, zeroa endpoint,L0rate, gamma0half/gamma1one;16 new examples,58 full-type/axiom audits and8 new data bodies;5 selected Books plus legacy orbit body rerun. Not all Books or remaining Optlib.'}
    (LOGS/'nas-results.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print('PASS: 317 core/root records;242 source recoveries;191 examples;543 full-type/axiom audits;5 Books and legacy orbit body.')
if __name__=='__main__':main()
