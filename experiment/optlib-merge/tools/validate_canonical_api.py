"""Strict current-state validator for explicitly authorized API deletion/coalescence.

Historical owner guards stay byte-identical and are replayed on their exact Git
subject. The current tree separately needs complete type/data, owner, consumer,
source-identity and write-set evidence. No existing name deletion is implicit.
"""
from pathlib import Path
import json,hashlib,subprocess,re,sys,copy
from canonical_api_model import compare,canonical_target
from git_reader import BlobSession,_ACTIVE,read_git_bytes
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/canonical-023';sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();ref=lambda f:dict(path=str(f.relative_to(R)),sha256=sha(f))
def checked(reference):
 f=R/reference['path'];assert sha(f)==reference['sha256'],str(f);return f

def validate(require_acceptance=True):
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 P=D/'architecture-023-plan.json';p=json.loads(P.read_text());v=json.loads((D/'architecture-023-validation.json').read_text());assert v['result']=='passed'and v['plan']==ref(P)and v['base_commit']==p['base_commit'];base=p['base_commit'];C=checked(v['candidate']);candidate=json.loads(C.read_text());assert candidate['plan']==ref(P)and candidate['base_commit']==base and candidate['implementation_commit']==v['implementation_commit']
 subprocess.run(['git','merge-base','--is-ancestor',v['implementation_commit'],'HEAD'],cwd=R,check=True)
 actual=set(subprocess.check_output(['git','diff','--name-only','--no-renames',base,v['implementation_commit']],cwd=R,text=True).splitlines());assert actual=={x['path']for x in candidate['file_changes']}
 for change in candidate['file_changes']:
  for commit,key in [(base,'before_sha256'),(v['implementation_commit'],'after_sha256')]:
   q=subprocess.run(['git','show',commit+':'+change['path']],cwd=R,capture_output=True);assert (hashlib.sha256(q.stdout).hexdigest()if q.returncode==0 else None)==change[key]
 assert {x['path']:x['sha256']for x in v['stable_current_files']}=={x['path']:x['after_sha256']for x in candidate['file_changes']if x['after_sha256']is not None and x['path']!='experiment/optlib-merge/docs/continuous-execution.json'}
 annex=json.loads(checked(v['acceptance_plan']).read_text());assert annex['plan']==ref(P);planned={x['path']for x in p['file_changes']};assert actual==planned|set(annex['auxiliary_paths']);assert len(annex['auxiliary_paths'])==len(set(annex['auxiliary_paths']))
 for item in annex['acceptance_tools']:checked(item)
 for item in v['stable_current_files']:checked(item)
 for name in ['git_reader.py','compare_transaction_expressions.py']:
  path='experiment/optlib-merge/tools/'+name;raw=subprocess.check_output(['git','show',base+':'+path],cwd=R);assert sha(R/path)==hashlib.sha256(raw).hexdigest()
 session=BlobSession(R);token=_ACTIVE.set(session)
 try:
  def old(path):return read_git_bytes(R,base,path)
  # Protect all historical admission tools, registry, contracts and accepted evidence.
  assert old('experiment/optlib-merge/docs/owner-revisions.json')==(D/'owner-revisions.json').read_bytes()
  prior=json.loads(checked(p['prior_validation']).read_text());assert p['prior_export']==prior['expression_inputs']['after']==v['before_export'];assert p['prior_registry']==ref(D/'owner-revisions.json');history=json.loads(checked(v['historical_guard_replay']).read_text());assert history['result']=='passed'and history['base_commit']==base
  assert {x['path']for x in history['original_tools']}=={'experiment/optlib-merge/tools/'+n for n in ['owner_revisions.py','public_refinement_guard.py','audit_expanded_owners.py','audit_refinement_owners.py','merge_list.py','render_merge_reports.py']}
  assert len(history['audits'])==2
  assert {json.loads(checked(x).read_text())['auditor']['path']for x in history['audits']}=={'experiment/optlib-merge/tools/audit_expanded_owners.py','experiment/optlib-merge/tools/audit_refinement_owners.py'}
  assert 'PASS both complete-owner audits and original report renderer'in checked(history['log']).read_text()
  assert history['command']==['python3','-B','experiment/optlib-merge/tools/render_merge_reports.py']
  for x in history['original_tools']:
   assert sha(R/x['path'])==x['sha256']==hashlib.sha256(old(x['path'])).hexdigest()
  def historical_ref(x):
   data=old(x['path'])
   if data is None:checked(x)
   else:assert hashlib.sha256(data).hexdigest()==x['sha256']
  historical_registry=json.loads(old('experiment/optlib-merge/docs/owner-revisions.json'))
  for x in history['audits']:
   audit=json.loads(checked(x).read_text());assert audit['result']=='passed'and audit['revision_id']=='architecture-022';assert audit['strict_validation']==p['prior_validation'] and audit['strict_candidate']==historical_registry['revisions'][-1]['candidate']
   for key in ['log','registry','catalog','strict_validation','strict_candidate','actual_owner_export','auditor']+(['unit_catalog']if 'unit_catalog'in audit else[]):historical_ref(audit[key])
  checked(history['log']);snapshot=json.loads(checked(history['snapshot']).read_text());assert snapshot['base_commit']==base
  tracked=subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines();assert set(snapshot['files'])==set(tracked)
  assert all(hashlib.sha256(old(path)).hexdigest()==h for path,h in snapshot['files'].items())
  for item in prior['immutable_historical_artifacts']+prior['expression_export_artifacts']+[p['prior_validation']]:checked(item)
  for record in prior['checked_records']:
   assert sha(R/record['log'])==record['log_sha256']
  for change in p['file_changes']:
   data=old(change['path']);assert (hashlib.sha256(data).hexdigest()if data is not None else None)==change['before_sha256']
   f=R/change['path'];assert (sha(f)if f.exists()else None)==change['candidate_sha256']
  # Exhaustive current inventory prevents changes outside the frozen transaction.
  current={str(f.relative_to(R)):sha(f)for directory in ['ReasLib','Books','experiment/optlib-merge/tests','test']for f in (R/directory).rglob('*.lean')};current['ReasLib.lean']=sha(R/'ReasLib.lean');assert current==v['current_lean_files']
  planned={x['path']:x for x in p['file_changes']}
  for path in set(current)|{s for s in tracked if s.endswith('.lean')and s.startswith(('ReasLib/','Books/','experiment/optlib-merge/tests/','test/'))}:
   prior_data=old(path);before=hashlib.sha256(prior_data).hexdigest()if prior_data is not None else None;after=current.get(path)
   if before!=after:assert path in planned
  # Exact source contracts, gates, graphs and old commit anchors remain historical.
  for filename,key in [('merge-list.json','entries'),('integration-units.json','units')]:
   historical=json.loads(old('experiment/optlib-merge/docs/'+filename));live=json.loads((D/filename).read_text());live.pop('canonical_api_cleanup')
   for row in live[key]:assert row.pop('canonical_target')==canonical_target(row['target'],p)
   assert live==historical
  assert len(json.loads((D/'merge-list.json').read_text())['entries'])==815
  assert len(json.loads((D/'integration-units.json').read_text())['units'])==439
  effects=json.loads((D/'merge-effects.json').read_text());effects.pop('canonical_api_cleanup');before_effects=json.loads(old('experiment/optlib-merge/docs/merge-effects.json'))
  canonical_effects=[]
  for batch in effects['batches']:
   canonical=batch.pop('canonical_targets');canonical_effects.append((batch['targets'],canonical))
   assert [(t['declaration'],t['origin'])for t in canonical]==[(p['symbol_renames'].get(t['declaration'],t['declaration']),t['origin'])for t in batch['targets']]
  assert effects==before_effects
  before=json.loads(checked(v['before_export']).read_text());after=json.loads(checked(v['after_export']).read_text());export_execution=json.loads(checked(v['after_export_execution']).read_text());assert export_execution['exit_code']==0;checked(export_execution);assert sha(R/export_execution['log'])==export_execution['log_sha256']
  from canonical_api_rewrite import rewrite
  original_program=(R/prior['expression_inputs']['after']['path']).with_suffix('.lean');program=rewrite(original_program.read_text())
  for module,destinations in p['module_map'].items():
   if len(destinations)==1:program=program.replace(chr(34)+module+chr(34),chr(34)+destinations[0]+chr(34))
  old_output=prior['expression_inputs']['after']['path'];assert (R/p['full_audit_source']).read_text()==program.replace(old_output,'experiment/optlib-merge/runtime/canonical-023/audit-full-expressions.json');assert (R/export_execution['path']).read_text()==program.replace(old_output,v['after_export']['path'])
  fresh=json.loads(checked(v['fresh_audit_export']).read_text());assert len(fresh)==len(after)and {e['name']:e for e in fresh}=={e['name']:e for e in after}
  aux=json.loads(checked(v['generated_auxiliary_map']).read_text());oldaux=json.loads(checked(v['before_auxiliaries']).read_text());newaux=json.loads(checked(v['after_auxiliaries']).read_text())
  assert aux['plan_sha256']==sha(P)and aux['before_export_sha256']==v['before_auxiliaries']['sha256']and aux['after_export_sha256']==v['after_auxiliaries']['sha256']
  parents={n.split('._proof_')[0]for n in aux['map']};old_public={e['name']:e for e in before};expected_old_owners={old_public[n]['owner'].replace('.','/')+'.lean'for n in parents};assert len(aux['old_compile_records'])==len(expected_old_owners)==3 and {x['path']for x in aux['old_compile_records']}==expected_old_owners
  for record in aux['old_compile_records']:
   assert record['exit_code']==0 and hashlib.sha256(old(record['path'])).hexdigest()==record['source_sha256'];assert sha(R/record['log'])==record['log_sha256']
  derived=sorted({n for e in before for field in ['type_expr','value_expr']if e[field]for n in re.findall(r'`(\w*euclidean\w*\._proof_\d+)',e[field])});assert aux['map']=={n:n.replace('euclidean','innerProduct')for n in derived}
  exact,obligations=compare(R,p,before,after,oldaux,newaux,aux['map']);kernel=json.loads(checked(v['kernel']).read_text());assert kernel['plan_sha256']==sha(P) and kernel['exit_code']==0 and kernel['exact_obligations']==exact and kernel['obligations']==obligations;assert kernel['before_sha256']==v['before_export']['sha256']and kernel['after_sha256']==v['after_export']['sha256'];checked(kernel);assert sha(R/kernel['log'])==kernel['log_sha256']
  assert {line.strip()for line in (R/kernel['log']).read_text().splitlines()if line.startswith('KERNEL_CANONICAL_OK ')}=={'KERNEL_CANONICAL_OK '+ob for ob in obligations}
  new_by_name={e['name']:e for e in after};assert len(new_by_name)==840
  for targets,canonical in canonical_effects:
   assert len(targets)==len(canonical)
   for t,now in zip(targets,canonical):
    name=p['symbol_renames'].get(t['declaration'],t['declaration']);expected={**t,'declaration':name,'file':new_by_name[name]['owner'].replace('.','/')+'.lean'if name in new_by_name else t['file']};assert now==expected
  assert set(aux['map'])=={e['name']for e in oldaux}and set(aux['map'].values())=={e['name']for e in newaux}
  owner_checks=[];old_by_name={e['name']:e for e in before}
  for e in before:
   new=new_by_name[p['symbol_renames'].get(e['name'],e['name'])];owner=new['owner'].replace('.','/')+'.lean';primary=next((old_by_name[a]for a,b in p['symbol_renames'].items()if b==e['name']and a!=e['name']),e)if e['name']in p['coalesced_aliases']else e;expected=p['module_map'].get(primary['owner'],[primary['owner']]);assert len(expected)==1 and new['owner']==expected[0];assert (R/owner).is_file();owner_checks.append(dict(before=e['name'],after=new['name'],old_owner=e['owner'],current_owner=owner,full_type_and_data_transport=True))
  # Consumers are current-source executions, not historical logs relabelled as new.
  context=json.loads(checked(v['consumer_context']).read_text());context_sha=context.pop('sha256');assert hashlib.sha256(json.dumps(context,sort_keys=True).encode()).hexdigest()==context_sha
  for path,h in context['inputs'].items():assert sha(R/path)==h,path
  main=json.loads(checked(v['consumer_results']).read_text());additional=json.loads(checked(v['additional_results']).read_text());extra_context=json.loads(checked(v['additional_context']).read_text());extra_sha=extra_context.pop('sha256');assert hashlib.sha256(json.dumps(extra_context,sort_keys=True).encode()).hexdigest()==extra_sha
  for path,h in extra_context['inputs'].items():assert sha(R/path)==h
  assert all(record['run_context_sha256']==context_sha for record in main)and all(record['run_context_sha256']==extra_sha for record in additional)
  certs=[r for r in main if r['kind']=='source_certificate'];smokes=[r for r in main if r['kind']=='architecture_smoke'];assert {r['prior_certificate']for r in certs if r.get('prior_certificate')}=={r['path']for r in prior['certificate_checks']};assert {r['prior_certificate']for r in smokes if r.get('prior_certificate')}=={r['path']for r in prior['architecture_smokes']};assert sum(r['path']==p['full_audit_source']for r in main)==1
  actual_books={r['path']for r in main if r['path'].startswith('Books/')};assert {r['path']for r in prior['book_consumers']+prior['book_import_closure']}<=actual_books;assert any(r['kind']=='legacy_orbit_contract'and r.get('prior_certificate')==prior['legacy_orbit_contract']['path']for r in main)
  records=main+additional
  for record in records:
   assert record['exit_code']==0 and sha(R/record['path'])==record['sha256']and sha(R/record['log'])==record['log_sha256']
  compiled={x['path']for x in records};assert all(path in compiled for path in p['changed_files']if path.startswith('Books/'))
  assert not any(path.startswith('Books/IntroductiontoRealAnalysisVolumeI')for path in p['changed_files'])
  core=json.loads(checked(v['core_results']).read_text());assert len(core)==370
  for record in core:assert record['exit_code']==0 and sha(R/record['path'])==record['sha256']and sha(R/record['log'])==record['log_sha256']
  assert set(x['path']for x in core)=={str(f.relative_to(R))for f in (R/'ReasLib').rglob('*.lean')}|{'ReasLib.lean'}
  for path in p['deleted_files']:
   assert not (R/path).exists()
   assert not (R/'.lake/build/lib/lean'/Path(path).with_suffix('.olean')).exists()
  assert 'ReasLibExperiment'not in(R/'lakefile.lean').read_text()
  for name in p['symbol_renames']:assert name not in new_by_name
  source_map=json.loads((R/'docs/integration/optlib/source-map.json').read_text());assert len(source_map['entries'])==815
  old_map=json.loads(old('docs/integration/optlib/source-map.json'));assert len({e['id']for e in source_map['entries']})==815;source_map.pop('canonical_api_cleanup');assert source_map.pop('schema_version')==4;source_map['schema_version']=old_map['schema_version'];source_map['location_revision']=old_map['location_revision']
  originals={e['id']:e for e in old_map['entries']};assert set(originals)=={e['id']for e in source_map['entries']}
  for entry in source_map['entries']:
   d=entry.pop('current_mathematical_destination');target=entry.pop('canonical_target');assert entry==originals[entry['id']];source_row=next(e for e in json.loads((D/'merge-list.json').read_text())['entries']if e['id']==entry['id']);assert target==canonical_target(source_row['target'],p)
   expected=copy.deepcopy(entry['mathematical_destination'])
   if 'formal_targets'in expected:expected['formal_targets']=[p['symbol_renames'].get(n,n)for n in expected['formal_targets']]
   if 'resolved_public_modules'in expected:expected['resolved_public_modules']={p['symbol_renames'].get(n,n):new_by_name[p['symbol_renames'].get(n,n)]['owner']if p['symbol_renames'].get(n,n)in new_by_name else m for n,m in expected['resolved_public_modules'].items()}
   if 'formal_owner'in expected:expected['formal_owner_sha256']=sha(R/expected['formal_owner'])
   assert d==expected
   if 'formal_owner'in d:assert sha(R/d['formal_owner'])==d['formal_owner_sha256']
   for name,mod in d.get('resolved_public_modules',{}).items():
    if name in new_by_name:assert new_by_name[name]['owner']==mod
  assert source_map==old_map
  if require_acceptance:
   registry=json.loads((D/'canonical-api-revisions.json').read_text());record=registry['revisions'][-1];assert record['status']=='accepted'and record['revision_id']=='architecture-023';assert record['plan']==ref(P)and record['candidate']==ref(C)and record['validation']==ref(D/'architecture-023-validation.json')and record['implementation_commit']==v['implementation_commit'];assert registry['historical_owner_registry']==p['prior_registry']
   required={(ref(P)['path'],ref(P)['sha256']),(ref(C)['path'],ref(C)['sha256']),(str((D/'architecture-023-validation.json').relative_to(R)),sha(D/'architecture-023-validation.json'))}
   for key in ['source_contract_review','canonical_api_review']:
    review=json.loads(checked(record[key]).read_text());assert review['verdict']=='approved'and review['implementation_commit']==v['implementation_commit'];assert required<={(x['path'],x['sha256'])for x in review['reviewed_files']}
   checkpoint=json.loads((D/'architecture-023-final-checkpoint.json').read_text());assert checkpoint['status']=='accepted'and checkpoint['validation']==record['validation']and checkpoint['implementation_commit']==v['implementation_commit']
  return dict(result='passed',revision='architecture-023',original_sources=815,original_units=439,original_conclusions=695,public_exports_before=847,public_exports_after=840,exact_transports=len(exact),kernel_transports=len(obligations),complete_current_owner_checks=owner_checks,core_records=len(core),consumer_records=len(records),new_mathematics=0)
 finally:_ACTIVE.reset(token);session.close()
if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser();parser.add_argument('--candidate',action='store_true');args=parser.parse_args();result=validate(require_acceptance=not args.candidate);(RT/('candidate-canonical-audit.json'if args.candidate else'current-canonical-audit.json')).write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');print('PASS current canonical API',len(result['complete_current_owner_checks']),'owners;',result['consumer_records'],'consumers')
