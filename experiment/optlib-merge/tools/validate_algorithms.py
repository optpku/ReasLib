"""Strict current-state acceptance for algorithm abstraction025.

Historical source contracts and accepted owner guards are immutable; the prior
validators run on exact historical Git subjects. This validator checks the new
proof bodies, complete changed-owner API, all168private source conclusions,
representation bridge, dependency closure and current ledgers independently.
"""
from pathlib import Path
import json,hashlib,subprocess,re,sys,copy
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/algorithms-025'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads((R/p).read_text())
def ref(p):return dict(path=str(p.relative_to(R)),sha256=sha(p))
def checked(x):
 p=R/x['path'];assert sha(p)==x['sha256'],p;return p
def validate(require_acceptance=True):
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 P=D/'algorithms-025-plan.json';p=json.loads(P.read_text());base=p['base_commit'];assert base=='9992cb29871fee702312d3852f613a47df40a97b'
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
 from git_reader import BlobSession,_ACTIVE,read_git_bytes
 session=BlobSession(R);token=_ACTIVE.set(session)
 try:
  old=lambda path:read_git_bytes(R,base,path)
  changed={x['path']for x in p['files']};assert len(changed)==4
  for x in p['files']:assert hashlib.sha256(old(x['path'])).hexdigest()==x['before_sha256']and sha(R/x['path'])==x['candidate_sha256']
  # Freeze every previous source, original proof/certificate and tool. Only the
  # four mathematical modules and explicit current-view/report records may vary.
  mutable=changed|{'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']}
  allold=subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines()
  assert all((R/path).read_bytes()==old(path)for path in allold if path not in mutable),'Unplanned old tracked edit/deletion'
  source_paths={'ReasLib.lean'}|{str(f.relative_to(R))for f in (R/'ReasLib').rglob('*.lean')};assert len(source_paths)==370
  assert source_paths=={n for n in allold if n=='ReasLib.lean'or n.startswith('ReasLib/')and n.endswith('.lean')}
  # Mathematical modules never depend on experiment/recovery; no admitted body.
  for path in changed:
   s=(R/path).read_text();assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',s);assert not re.search(r'^\s*(?:private\s+|public\s+)?axiom\b',s,re.M);assert not re.search(r'^\s*(?:public\s+)?import\s+.*(?:experiment|Recovery)',s,re.M)
  parent=read('experiment/optlib-merge/docs/architecture-023-validation.json');ctx=json.loads(checked(parent['consumer_context']).read_text())['inputs']
  external={path:h for path,h in ctx.items()if path.startswith('.lake/packages/')}
  assert all(sha(R/path)==h for path,h in external.items()),'External dependency source changed'
  assert set(external)=={str(f.relative_to(R))for f in(R/'.lake/packages').rglob('*.lean')}
  core=read('experiment/optlib-merge/runtime/algorithms-025/core-results.json');assert len(core)==9
  imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.]+)',re.M);mods={n[:-5].replace('/','.'):n for n in source_paths};aff={n[:-5].replace('/','.')for n in changed}
  while True:
   nxt=aff|{m for m,path in mods.items()if any(d in aff for d in imp.findall((R/path).read_text()))}
   if nxt==aff:break
   aff=nxt
  assert {x['path']for x in core}=={mods[m]for m in aff}
  def check_records(records):
   for x in records:
    assert x['exit_code']==0 and sha(R/x['path'])==x['sha256']and sha(R/x['log'])==x['log_sha256']
    cmd=x['command'];assert cmd[:3]==['lake','env','lean']and 'build'not in cmd
  check_records(core)
  export_check=read('experiment/optlib-merge/runtime/algorithms-025/after-export-check.json');check_records([export_check])
  before=read('experiment/optlib-merge/runtime/algorithms-025/before-exports-selected.json');after=read('experiment/optlib-merge/runtime/algorithms-025/after-exports.json')
  before_public={x['name']:x for x in before if not x['name'].startswith('_private.')};after_public={x['name']:x for x in after if not x['name'].startswith('_private.')};assert len(before_public)==11 and len(after_public)==12
  new_name='Antitone.le_div_mul_succ_of_mul_le_sub';assert set(after_public)==set(before_public)|{new_name}
  from canonical_api_model import alpha_function
  alpha=alpha_function(R)
  for n,x in before_public.items():
   y=after_public[n];assert x['owner']==y['owner']and alpha(x['type_expr'])==alpha(y['type_expr'])and x['value_expr']==y['value_expr']and set(x['axioms'])==set(y['axioms'])
  assert all(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}for x in after)
  assert all('sorryAx'not in x['type_expr']and 'sorryAx'not in(x['value_expr']or'')for x in after)
  private_ids=p['private_source_ids'];assert len(private_ids)==len(set(private_ids))==168
  smpath='docs/integration/optlib/source-map.json';sm=read(smpath);sm0=json.loads(old(smpath));marker=sm.pop('algorithm_refinement');assert marker['revision_id']=='algorithms-025'
  assert len(sm['entries'])==815 and len({x['id']for x in sm['entries']})==815
  targets={x['id']:x for x in sm['entries']};oldtargets={x['id']:x for x in sm0['entries']};assert set(targets)==set(oldtargets)
  for sid in private_ids:
   dest=targets[sid]['current_mathematical_destination'];prior=oldtargets[sid]['current_mathematical_destination'];assert dest['formal_owner']=='ReasLib/Optimization/Algorithms/ADMM/Convex.lean';assert sha(R/dest['formal_owner'])==dest['formal_owner_sha256'];assert dest.pop('proof_refinement')=='algorithms-025'
   name=dest['lexical_private_identity'];hits=[x for x in after if x['name'].endswith('.'+name)];oldhits=[x for x in before if x['name'].endswith('.'+name)];assert len(hits)==len(oldhits)==1 and hits[0]['is_theorem']and oldhits[0]['is_theorem'];assert hits[0]['type_expr']and '...'not in hits[0]['type_expr'];dest['formal_owner_sha256']=prior['formal_owner_sha256']
  assert sm==sm0,'Historical source metadata changed'
  joint=[x for x in after if x['name'].endswith('.ADMM.Proof.selected_center_tendsto')];assert len(joint)==1 and joint[0]['is_theorem']
  assert len([x for x in after if x['name'].startswith('_private.')])==169
  for name in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json']:
   x=read('experiment/optlib-merge/docs/'+name);m=x.pop('algorithm_refinement');assert m['revision_id']=='algorithms-025'and x==json.loads(old('experiment/optlib-merge/docs/'+name))
  state=read('experiment/optlib-merge/docs/continuous-execution.json');assert state.pop('algorithm_refinement')=='algorithms-025'and state==json.loads(old('experiment/optlib-merge/docs/continuous-execution.json'))
  consumers=read('experiment/optlib-merge/runtime/algorithms-025/tracked-consumers.json');assert len(consumers)==62;check_records(consumers)
  tracked={str(f.relative_to(R))[:-5].replace('/','.'):f for dirname in ['Books','experiment/optlib-merge/tests']for f in(R/dirname).rglob('*.lean')if f.name!='Algorithms025Bridge.lean'};consumer_imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M);cs=set()
  while True:
   ns=cs|{m for m,f in tracked.items()if any(n.replace('«','').replace('»','')in aff|cs for n in consumer_imp.findall(f.read_text()))}
   if ns==cs:break
   cs=ns
  assert {x['path']for x in consumers}=={str(tracked[m].relative_to(R))for m in cs}
  extra=read('experiment/optlib-merge/runtime/algorithms-025/additional-checks.json');assert any(x['path']=='experiment/optlib-merge/tests/Algorithms025Bridge.lean'for x in extra);assert len(extra)>=4;check_records(extra)
  for name in ['source-contract-review.json','canonical-api-review.json']:
   review=read('experiment/optlib-merge/docs/batches/algorithms-025-'+name);assert review['verdict']=='approved'and not review['blocking_findings'];assert all(checked(x)for x in review['reviewed_files'])
  source_review=read('experiment/optlib-merge/docs/batches/algorithms-025-source-contract-review.json');assert source_review['matching_mathematical_statements_after_explicit_context_transport']==168
  history=read('experiment/optlib-merge/runtime/algorithms-025/historical-validation.json');assert {x['subject']for x in history}=={'expanded-and-refinement','canonical','headers'}
  for x in history:assert x['result']=='passed'and x['isolated_git_index'];checked(x['log']);checked(x['snapshot'])
  effects=read('experiment/optlib-merge/docs/algorithms-025-effects.json');assert effects['new_public_mathematical_helpers']==1 and effects['original_source_count']==815 and effects['private_source_conclusions_retained']==168
  for n in ['MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']:
   text=(B/n).read_text();prior=old('experiment/optlib-merge/'+n).decode();assert text.startswith(prior)and 'algorithms-025'in text[len(prior):]
  result=dict(result='passed',revision_id='algorithms-025',base_commit=base,plan=ref(P),public_types_preserved=11,new_public_helpers=1,private_source_conclusions=168,private_joint_core=1,core_fresh=9,core_retained_exact_source=361,tracked_consumers_fresh=62,additional_checks=len(extra),original_sources=815,original_conclusions=695,original_units=439,old_tools_contracts_gates_anchors_unchanged=True,public_types=ref(RT/'after-exports.json'),core=ref(RT/'core-results.json'),consumers=ref(RT/'tracked-consumers.json'),additional=ref(RT/'additional-checks.json'),history=ref(RT/'historical-validation.json'),effects=ref(D/'algorithms-025-effects.json'),reviews=[ref(D/'batches'/('algorithms-025-'+n))for n in ['source-contract-review.json','canonical-api-review.json']])
  if require_acceptance:
   checkpoint=read('experiment/optlib-merge/docs/algorithms-025-checkpoint.json');assert checkpoint['status']=='accepted'and checkpoint['validation']==ref(D/'algorithms-025-validation.json')and checkpoint['validator']==ref(Path(__file__).resolve())
  return result
 finally:_ACTIVE.reset(token);session.close()
if __name__=='__main__':
 result=validate('--candidate'not in sys.argv);(D/'algorithms-025-validation.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');print('PASS algorithms025:11existingpublictypes,168privateconclusions,9core,62trackedconsumers,original815IDs')
