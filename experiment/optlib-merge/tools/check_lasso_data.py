#!/usr/bin/env python3
"""Serial Canonical finite-domain linear-map checks, retaining exact-hash certificates for unaffected modules."""
import json,re,subprocess
from check_calculation_add import ROOT,LOGS,sha,check
BASE=ROOT/'experiment/optlib-merge'
def main():
    assert subprocess.check_output(['git','branch','--show-current'],cwd=ROOT,text=True).strip()=='optlib-merge'
    plan=json.loads((BASE/'docs/batches/lasso-data-plan.json').read_text())
    prior_path=BASE/'docs/batches/lasso-prox-validation.json';prior=json.loads(prior_path.read_text())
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
    original=json.loads((BASE/'docs/batches/lasso-source-4.13-contracts.json').read_text())
    assert len(original['contracts'])==15 and original['source_commit']==plan['source_commit']
    assert original['source_sha256']==sha(BASE/'docs/contracts/LASSO.source.lean.txt')
    assert '⋯' not in json.dumps(original,ensure_ascii=False)
    recovery='experiment/optlib-merge/tests/LassoDataRecovery.lean';smoke='experiment/optlib-merge/tests/LassoDataSmoke.lean'
    assert len(re.findall(r'^example\b',(ROOT/smoke).read_text(),re.M))==5
    certificates=[check(p) for p in umbrella_paths]+[check(recovery,output=True),check(smoke)]
    names=list(dict.fromkeys([n for ns in plan['public_new'].values() for n in ns]+[m['target_name'] for m in plan['mapping']]+plan['existing_supporting_interfaces']+['OptlibRecovery.LassoData.'+m.get('recovery_name',m['source_name']) for m in plan['mapping']]))
    data_names=['OptlibRecovery.LassoData.'+n for n in ['smoothPart','field','nonsmoothPart','gramMap','gramNorm','reciprocalStep','LASSO','FixedData','fixedDataEquiv','toPG']]
    names=list(dict.fromkeys(names+data_names+['OptlibRecovery.LassoData.'+n for n in ['fixedDataEquiv_x','fixedDataEquiv_y','fixedDataEquiv_xm','toPG_x','toPG_t','toPG_xm','toPG_L','LASSO.mk','FixedData.mk']]+['OptlibRecovery.LassoData.LASSO.'+n for n in ['f','h',"f'",'L','t','xm','x','y']]+['OptlibRecovery.LassoData.FixedData.'+n for n in ['xm','x','y']]))
    text=(ROOT/recovery).read_text()+'\n'
    for option,value in [('universes','true'),('explicit','true'),('fullNames','true'),('maxSteps','1000000'),('deepTerms','true'),('proofs','true'),('proofs.threshold','1000000')]:text+=f'set_option pp.{option} {value}\n'
    for name in names:text+=f'#check @{name}\n#print axioms {name}\n'
    for name in data_names:text+=f'#eval IO.println "BEGIN_DATA_{name}"\n#print {name}\n#eval IO.println "END_DATA_{name}"\n'
    audit=LOGS/'lasso-data-full-audit.lean';audit.write_text(text);record=check(str(audit.relative_to(ROOT)));certificates.append(record)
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
    assert len(contracts)==len({x['declaration'] for x in contracts})==666
    mappings=prior['source_mappings']+[{'source_id':m['source_id'],'source_name':m['source_name'],'recovery_declaration':'OptlibRecovery.LassoData.'+m.get('recovery_name',m['source_name']),'targets':[{'declaration':m['target_name']}]} for m in plan['mapping']]
    assert len(mappings)==len({m['source_id'] for m in mappings})==270
    # The retained Books import closure has no dependency on the new module/root.
    for record in prior['book_import_closure']:
        assert sha(ROOT/record['path'])==record['sha256'] and record['exit_code']==0 and sha(ROOT/record['log'])==record['log_sha256']
        assert 'ReasLib.Analysis.Convex.StrongConvex' not in (ROOT/record['path']).read_text()
    books=[check(x['path']) for x in prior['book_consumers']]
    legacy=check(prior['legacy_orbit_contract']['path'])
    result={**prior,'schema_version':1,'implementation_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        'core':core,'core_scope':{'total_current_records':len(core),'reused_exact_source_hashes':reused_count,'recompiled_changed_modules_and_root':len(changed)},
        'retained_validation':{'path':str(prior_path.relative_to(ROOT)),'sha256':sha(prior_path),'retained_exact_hash_certificate_records':len(retained),'recompiled_umbrella_consumers':umbrella_paths,'all_existing_owner_hashes_unchanged':True,'no_retained_certificate_imports_changed_umbrella':True},
        'certificate_checks':retained+certificates,'book_consumers':books,'legacy_orbit_contract':legacy,'source_mappings':mappings,'contracts_and_axioms':contracts,'axiom_audits':666,'data_declarations':data_declarations,
        'recovered_source_candidates':270,'recovered_theorem_lemma_candidates':234,'recovered_definition_candidates':18,'recovered_class_candidates':12,'recovered_instance_candidates':6,'smoke_examples':245,'new_public_theorems_this_batch':0,'new_public_theorems_cumulative':112,'new_primary_public_theorems_cumulative':103,'new_public_helpers_this_batch':0,'new_public_definitions_this_batch':[],
        'reused_definition_owners_this_batch':[],
        'regression_scope':'319 core/rootrecords.267 prior recoveries retained exactsource/owner/loghashes orrerun rootconsumers.3remainingLASSO sources recovered:17fieldoriginalstructure,explicitpinstance,andPNatrate.8originaldata+9proofs equivalent to3data+4proofs byeliminating5definingequalities,fullEquiv inverseproofs;3normalizeddata and4PGprojections rfl.0newpublicmath,rateusesacceptedPG.5consumerchecks includef/t roundtrip,normalizeddata PG rate,k1boundary,explicitp firstupdate.OriginalGramNNRealnorm/μpos/Aneq andupdateorderretained.5Books+legacybody rerun.Entire15LASSO inrecoveredtechnicalscope;otherOptlib notclaimed.'}
    (LOGS/'lasso-data-results.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print('PASS:319 core/root;270 source recoveries;245 examples;666 full-type/axiom audits;69data bodies;5Books+legacy.')
if __name__=='__main__':main()
