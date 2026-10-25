"""Strict current acceptance for canonical BCD and metric KL refinement027.

Original acceptance tools/contracts are immutable and checked on exact historical
subjects. Current proof bodies, complete owner exports, explicit old-type kernel
recoveries, source destinations and consumers are separate obligations.
"""
from pathlib import Path
import json,re,hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/bcd-027'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def ref(p):return dict(path=str(p.relative_to(R)),sha256=sha(p))
def read(p):return json.loads((R/p).read_text())
def checked(x):
 p=R/x['path'];assert sha(p)==x['sha256'],p;return p

def validate(require_acceptance=True):
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 P=D/'bcd-027-plan.json';p=json.loads(P.read_text());base=p['base_commit'];assert base=='5362d65cef14667933e79cb140227a4f8ac008fa'
 from git_reader import BlobSession,_ACTIVE,read_git_bytes
 session=BlobSession(R);token=_ACTIVE.set(session)
 try:
  old=lambda path:read_git_bytes(R,base,path)
  baseline=read('experiment/optlib-merge/runtime/bcd-027/baseline-validation.json');assert baseline['result']=='passed'and baseline==json.loads(old('experiment/optlib-merge/docs/copyright-026-validation.json'))
  changed={x['path']for x in p['files']};formal={x for x in changed if x.startswith('ReasLib/')};assert len(formal)==2 and len(changed)==5
  for x in p['files']:assert hashlib.sha256(old(x['path'])).hexdigest()==x['before_sha256']and sha(R/x['path'])==x['candidate_sha256']
  mutable=changed|{'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']}
  allold=subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines();assert all((R/path).read_bytes()==old(path)for path in allold if path not in mutable),'Unplanned tracked edit or old-tool change'
  paths={'ReasLib.lean'}|{str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')};assert len(paths)==370
  assert paths=={n for n in allold if n=='ReasLib.lean'or n.startswith('ReasLib/')and n.endswith('.lean')}
  for path in formal:
   s=(R/path).read_text();assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',s);assert not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',s,re.M);assert not re.search(r'^\s*(?:public\s+)?import\s+.*(?:experiment|Recovery)',s,re.M)
  parent=read('experiment/optlib-merge/docs/architecture-023-validation.json');ctx=json.loads(checked(parent['consumer_context']).read_text())['inputs'];external={path:h for path,h in ctx.items()if path.startswith('.lake/packages/')};assert all(sha(R/path)==h for path,h in external.items());assert set(external)=={str(f.relative_to(R))for f in(R/'.lake/packages').rglob('*.lean')}
  assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
  before=read('experiment/optlib-merge/runtime/bcd-027/before-exports.json');after=read('experiment/optlib-merge/runtime/bcd-027/after-exports.json');a={x['name']:x for x in after};b={x['name']:x for x in before};assert len(b)==12 and len(a)==13
  helper='summable_dist_of_kl_of_compact';weakened=set(p['weakened_public_types']);assert weakened=={'BCD.IsOrbit.exists_frechet_subgradient_bound','BCD.IsOrbit.isCritical_of_mapClusterPt'}and set(a)==set(b)|{helper}
  for n,x in b.items():
   assert x['owner']==a[n]['owner']and x['value_expr']==a[n]['value_expr']
   if n not in weakened:assert x['type_expr']==a[n]['type_expr']
   else:assert x['type_expr']!=a[n]['type_expr']
  assert all(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}for x in after)
  assert all('sorryAx'not in x['type_expr']and '_private.'not in x['type_expr']for x in after)
  from canonical_api_model import alpha_function
  alpha=alpha_function(R);recoveries=read('experiment/optlib-merge/runtime/bcd-027/old-type-recoveries.json');assert len(recoveries)==2
  for x,n in zip(recoveries,['BCD.IsOrbit.exists_frechet_subgradient_bound','BCD.IsOrbit.isCritical_of_mapClusterPt']):assert alpha(x['type_expr'])==alpha(b[n]['type_expr'])and set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}
  # The three existing consumers retain their literal source statements; only
  # exactly planned applications of the removed hypotheses may change.
  for path in changed-formal:
   s=old(path).decode()
   if path.endswith('BCDPublicSmoke.lean'):s=s.replace('ho.exists_frechet_subgradient_bound hH hLip ht hstep','ho.exists_frechet_subgradient_bound hH hLip ht')
   elif path.endswith('BCDFinePublicRecovery.lean'):s=s.replace('(step_valid (alg:=alg) γ hγ).1 (step_valid (alg:=alg) γ hγ).2\n      (alg.hf _)','(step_valid (alg:=alg) γ hγ).1\n      (alg.hf _)')
   elif path.endswith('MathematicalPublicRefinementSmoke.lean'):s=s.replace('horbit.isCritical_of_mapClusterPt hH hL ht hsmall hf hg hs hp','horbit.isCritical_of_mapClusterPt hH hL ht hf hg hs hp')
   else:raise AssertionError(path)
   assert (R/path).read_text()==s
  core=read('experiment/optlib-merge/runtime/bcd-027/core-results.json');imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M);mods={n[:-5].replace('/','.'):n for n in paths};aff={n[:-5].replace('/','.')for n in formal}
  while True:
   ns=aff|{m for m,path in mods.items()if any(n in aff for n in imp.findall((R/path).read_text()))}
   if ns==aff:break
   aff=ns
  assert len(core)==4 and {x['path']for x in core}=={mods[m]for m in aff}
  def checks(records):
   for x in records:assert x['exit_code']==0 and sha(R/x['path'])==x['sha256']and sha(R/x['log'])==x['log_sha256']and x['command'][:3]==['lake','env','lean']and 'build'not in x['command']
  checks(core);checks([read('experiment/optlib-merge/runtime/bcd-027/export-check.json'),read('experiment/optlib-merge/runtime/bcd-027/old-type-recovery-check.json')])
  consumers=read('experiment/optlib-merge/runtime/bcd-027/tracked-consumers.json');assert len(consumers)==61;checks(consumers)
  ts={str(f.relative_to(R))[:-5].replace('/','.'):str(f.relative_to(R))for dirname in ['Books','experiment/optlib-merge/tests']for f in(R/dirname).rglob('*.lean')if f.name!='BCDCanonicalRecovery.lean'};cs=set()
  while True:
   ns=cs|{m for m,path in ts.items()if any(n.replace('«','').replace('»','')in aff|cs for n in imp.findall((R/path).read_text()))}
   if ns==cs:break
   cs=ns
  assert {x['path']for x in consumers}=={ts[m]for m in cs}
  additional=read('experiment/optlib-merge/runtime/bcd-027/additional-checks.json');assert len(additional)==3;checks(additional)
  source_map_path='docs/integration/optlib/source-map.json';sm=read(source_map_path);prior=json.loads(old(source_map_path));assert sm.pop('bcd_refinement')['revision_id']=='bcd-027'and len(sm['entries'])==815
  source_ids=p['source_ids'];assert source_ids==[f'OPTLIB-{n:04d}'for n in range(240,293)]
  for e in sm['entries']:
   if e['id']in source_ids:assert e['current_mathematical_destination'].pop('refinement_revision')=='bcd-027'
  assert sm==prior
  for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json']:
   path='experiment/optlib-merge/docs/'+n;x=read(path);assert x.pop('bcd_refinement')['revision_id']=='bcd-027'and x==json.loads(old(path))
  path='experiment/optlib-merge/docs/continuous-execution.json';x=read(path);assert x.pop('bcd_refinement')['revision_id']=='bcd-027'and x==json.loads(old(path))
  effects=read('experiment/optlib-merge/docs/bcd-027-effects.json');assert effects['original_sources']==815 and effects['source_propositions']==37 and effects['source_auxiliary_data']==16 and effects['new_public_mathematical_helpers']==1 and effects['new_source_acceptances']==0
  for name in ['source-contract-review','canonical-api-review']:
   review=read('experiment/optlib-merge/docs/batches/bcd-027-'+name+'.json');assert review['verdict']=='approved'and not review['blocking_findings'];assert all(checked(x)for x in review['reviewed_files'])
  history=read('experiment/optlib-merge/runtime/bcd-027/historical-validation.json');assert {x['subject']for x in history}=={'expanded-and-refinement','copyright'}
  for x in history:assert x['result']=='passed'and x['isolated_git_index'];checked(x['log']);checked(x['snapshot'])
  for name in ['MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']:
   current=(B/name).read_text();prior=old('experiment/optlib-merge/'+name).decode();assert current.startswith(prior)and 'bcd-027'in current[len(prior):]
  result=dict(result='passed',revision_id='bcd-027',base_commit=base,plan=ref(P),original_sources=815,original_conclusions=695,original_units=439,affected_sources=53,source_propositions=37,source_auxiliary_data=16,old_public_scope=12,new_public_scope=13,public_types_exact=10,public_types_recovered_by_full_old_type_proofs=2,new_public_helpers=1,fresh_core_modules=4,unchanged_core_modules=366,tracked_consumers=61,additional_certificates=3,old_tools_contracts_gates_anchors_unchanged=True,core=ref(RT/'core-results.json'),consumers=ref(RT/'tracked-consumers.json'),additional=ref(RT/'additional-checks.json'),old_types=ref(RT/'old-type-recoveries.json'),history=ref(RT/'historical-validation.json'),effects=ref(D/'bcd-027-effects.json'),reviews=[ref(D/'batches'/('bcd-027-'+n+'.json'))for n in ['source-contract-review','canonical-api-review']])
  if require_acceptance:
   cp=read('experiment/optlib-merge/docs/bcd-027-checkpoint.json');assert cp['status']=='accepted'and cp['validation']==ref(D/'bcd-027-validation.json')and cp['validator']==ref(Path(__file__).resolve())
  return result
 finally:_ACTIVE.reset(token);session.close()
if __name__=='__main__':
 x=validate('--candidate'not in sys.argv);(D/'bcd-027-validation.json').write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n');print('PASS BCD027:53sources;10exacttypes+2oldtypeproofs;4core;61consumers;3certificates')
