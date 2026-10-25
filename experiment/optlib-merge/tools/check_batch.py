#!/usr/bin/env python3
"""Serial fixed-version checks for a frozen migration batch; never promote ledger gates.

Retain old certificates only under unchanged source/log/core-owner hashes. Compile all
root consumers again, then recovery, usage examples, full types/bodies and axiom audits.
"""
import json,re,subprocess
from collections import Counter
from check_calculation_add import ROOT,LOGS,sha,check
BASE=ROOT/'experiment/optlib-merge'
def recorded_log_path(path):
    direct=ROOT/path
    if direct.is_file():return direct
    move=json.loads((BASE/'relocation.json').read_text())['ignored_runtime_prefix']
    assert path.startswith(move['old_path']+'/'),path
    return ROOT/move['new_path']/path[len(move['old_path'])+1:]
def run(stem):
    assert re.fullmatch('[a-z0-9-]+',stem)
    assert subprocess.check_output(['git','branch','--show-current'],cwd=ROOT,text=True).strip()=='optlib-merge'
    plan=json.loads((BASE/f'docs/batches/{stem}-plan.json').read_text());cfg=plan['validation']
    prior_path=ROOT/cfg['prior_validation'];prior=json.loads(prior_path.read_text())
    unchanged=cfg.get('reuse_unchanged_core',False)
    if unchanged:assert not plan['public_new'] and not plan['public_new_definitions']
    assert 'version 4.30.0' in subprocess.check_output(['lake','env','lean','--version'],cwd=ROOT,text=True)
    assert sha(ROOT/'lake-manifest.json')==prior['manifest_sha256']
    for package in json.loads((ROOT/'lake-manifest.json').read_text())['packages']:
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT/'.lake/packages'/package['name'],text=True).strip()==package['rev']
    retained,roots=[],[]
    for record in prior['certificate_checks']:
        assert record['exit_code']==0 and sha(ROOT/record['path'])==record['sha256']
        assert sha(ROOT/record['log'])==record['log_sha256']
        if not unchanged and re.search(r'^\s*(?:public\s+)?import\s+ReasLib\s*$',(ROOT/record['path']).read_text(),re.M):roots.append(record['path'])
        else:retained.append(record)
    assert len(roots)==len(set(roots))
    expected={str(p.relative_to(ROOT)) for p in (ROOT/'ReasLib').rglob('*.lean')}|{'ReasLib.lean'}
    changed=set() if unchanged else set(plan['public_new'])|{'ReasLib.lean'}
    previous_core=json.loads((LOGS/'core-results.json').read_text());core=[r for r in previous_core if r['path'] not in changed]
    assert {r['path'] for r in core}==expected-changed
    for r in core:
        assert r['exit_code']==0 and sha(ROOT/r['path'])==r['sha256']
        if unchanged:assert sha(recorded_log_path(r['log']))==r['log_sha256']
    for file,names in plan['public_new'].items():
        body=(ROOT/file).read_text();assert sha(ROOT/file)==plan['candidate_sha256'][file]
        assert set(re.findall(r'^theorem\s+([^\s(]+)',body,re.M))==set(names)
        assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom)\b',body)
    reused=len(core)
    if unchanged:
        assert {r['path']:r['sha256'] for r in core}=={r['path']:r['sha256'] for r in prior['core']}
    else:core += [check(p,output=True) for p in plan['public_new']]+[check('ReasLib.lean',output=True)]
    (LOGS/'core-results.json').write_text(json.dumps(core,indent=2)+'\n')
    original=json.loads((ROOT/cfg['original_contract']).read_text())
    assert original['source_commit']==plan['source_commit'] and original['source_path']==plan['source_path']
    assert original['source_sha256']==plan['source_sha256']==sha(ROOT/cfg['snapshot'])
    assert set(plan['selected_source_ids'])<={c['source_id'] for c in original['contracts']}
    assert '⋯' not in json.dumps(original,ensure_ascii=False)
    recovery,smoke=cfg['recovery'],cfg['smoke']
    for path in (recovery,smoke):assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom)\b',(ROOT/path).read_text())
    count=len(re.findall(r'^example\b',(ROOT/smoke).read_text(),re.M));assert count==cfg['new_smoke_examples']
    certificates=[check(p) for p in roots]+[check(p,output=True) for p in cfg.get('pre_recoveries',[])]+[check(recovery,output=True),check(smoke)]
    def targets(m):return m.get('targets',[{'declaration':m['target_name'],'file':m['target_file']}])
    def recovered(m):return cfg['namespace']+'.'+m.get('recovery_name',m['source_name'])
    data_names=cfg.get('data_names',[])
    names=list(dict.fromkeys([n for ns in plan['public_new'].values() for n in ns]+[t['declaration'] for m in plan['mapping'] for t in targets(m)]+plan.get('existing_supporting_interfaces',[])+[recovered(m) for m in plan['mapping']]+cfg.get('extra_audit_names',[])+data_names))
    body=(ROOT/recovery).read_text()+'\n'
    for option,value in [('universes','true'),('explicit','true'),('fullNames','true'),('maxSteps','1000000'),('deepTerms','true'),('proofs','true'),('proofs.threshold','1000000')]:body+=f'set_option pp.{option} {value}\n'
    for n in names:body+=f'#check @{n}\n#print axioms {n}\n'
    for n in data_names:body+=f'#eval IO.println "BEGIN_DATA_{n}"\n#print {n}\n#eval IO.println "END_DATA_{n}"\n'
    audit=LOGS/f'{stem}-full-audit.lean';audit.write_text(body);record=check(str(audit.relative_to(ROOT)));certificates.append(record)
    output=(ROOT/record['log']).read_text();assert '⋯' not in output
    contracts=list(prior['contracts_and_axioms']);position=0;private=set(cfg.get('private_audit_names',[]))
    for n in names:
        printed=(r"_private\.[^']*\."+re.escape(n)) if n in private else re.escape(n)
        match=re.search("'"+printed+"'"+r' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)',output[position:]);assert match,n
        axioms=[re.sub(r'\.\{[^}]*\}','',x.strip()) for x in (match[1] or '').split(',') if x.strip()]
        assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
        c={'declaration':n,'type_display':output[position:position+match.start()].strip(),'axioms':axioms}
        old=next((x for x in contracts if x['declaration']==n),None)
        if old:assert old==c,(n,old,c)
        else:contracts.append(c)
        position+=match.end()
    data=list(prior['data_declarations'])
    for n in data_names:
        match=re.search('BEGIN_DATA_'+re.escape(n)+r'\n(.*?)\nEND_DATA_'+re.escape(n),output,re.S);assert match,n
        entry={'declaration':n,'body_display':match[1]};old=next((x for x in data if x['declaration']==n),None)
        if old:assert old==entry
        else:data.append(entry)
    assert len(contracts)==len({c['declaration'] for c in contracts})
    mappings=prior['source_mappings']+[{'source_id':m['source_id'],'source_name':m['source_name'],'recovery_declaration':recovered(m),'targets':[{'declaration':t['declaration']} for t in targets(m)]} for m in plan['mapping']]
    assert len(mappings)==len({m['source_id'] for m in mappings})
    for r in prior['book_import_closure']:assert r['exit_code']==0 and sha(ROOT/r['path'])==r['sha256'] and sha(ROOT/r['log'])==r['log_sha256']
    if unchanged:
        for r in prior['book_consumers']+[prior['legacy_orbit_contract']]:
            assert r['exit_code']==0 and sha(ROOT/r['path'])==r['sha256'] and sha(ROOT/r['log'])==r['log_sha256']
        books=prior['book_consumers'];legacy=prior['legacy_orbit_contract']
    else:
        books=[check(r['path']) for r in prior['book_consumers']];legacy=check(prior['legacy_orbit_contract']['path'])
    kinds=Counter(m['source_kind'] for m in plan['mapping']);fresh=sum(len(ns) for ns in plan['public_new'].values());helpers=len(plan['public_helper_declarations'])
    result={**prior,'schema_version':1,'implementation_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
      'core':core,'core_scope':{'total_current_records':len(core),'reused_exact_source_hashes':reused,'recompiled_changed_modules_and_root':len(changed)},
      'retained_validation':{'path':str(prior_path.relative_to(ROOT)),'sha256':sha(prior_path),'retained_exact_hash_certificate_records':len(retained),'recompiled_umbrella_consumers':roots,'all_existing_owner_hashes_unchanged':True,'no_retained_certificate_imports_changed_umbrella':True,'all_core_and_umbrella_unchanged':unchanged,'unchanged_book_consumers_retained_with_exact_hashes':unchanged,'historical_core_logs_resolved_by_relocation_sha256':sha(BASE/'relocation.json') if unchanged else None},
      'certificate_checks':retained+certificates,'book_consumers':books,'legacy_orbit_contract':legacy,'source_mappings':mappings,'contracts_and_axioms':contracts,'axiom_audits':len(contracts),'data_declarations':data,
      'recovered_source_candidates':len(mappings),'recovered_theorem_lemma_candidates':prior['recovered_theorem_lemma_candidates']+kinds['theorem']+kinds['lemma'],'recovered_definition_candidates':prior['recovered_definition_candidates']+kinds['def'],'recovered_class_candidates':prior['recovered_class_candidates']+kinds['class']+kinds['structure'],'recovered_instance_candidates':prior['recovered_instance_candidates']+kinds['instance'],
      'smoke_examples':prior['smoke_examples']+count,'new_public_theorems_this_batch':fresh,'new_public_theorems_cumulative':prior['new_public_theorems_cumulative']+fresh,'new_primary_public_theorems_cumulative':prior['new_primary_public_theorems_cumulative']+fresh-helpers,'new_public_helpers_this_batch':helpers,'new_public_definitions_this_batch':[n for ns in plan['public_new_definitions'].values() for n in ns],'reused_definition_owners_this_batch':[],'regression_scope':cfg['regression_scope']}
    for key,val in cfg['expected'].items():assert result[key]==val,(key,result[key],val)
    (LOGS/f'{stem}-results.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print('PASS:',len(core),'core/root;',len(mappings),'source recoveries;',result['smoke_examples'],'examples;',len(contracts),'full-type/axiom audits;',len(data),'data bodies;5Books+legacy.')
if __name__=='__main__':
    import sys
    run(sys.argv[1])
