"""Current acceptance for shared EReal pair core and cluster criticality032; historical guards remain immutable."""
from pathlib import Path
import json,re,hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/ereal-cluster-032'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
read=lambda p:json.loads((R/p).read_text())
def checked(x):
 p=R/x['path'];assert sha(p)==x['sha256'],p;return p
def validate(require_acceptance=True):
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 p=read('experiment/optlib-merge/docs/ereal-cluster-032-plan.json');base=p['base_commit'];assert base=='f2b300c3ee50b0f8bf596dfffad8bd44d155c2c1'
 from git_reader import BlobSession,_ACTIVE,read_git_bytes
 s=BlobSession(R);tok=_ACTIVE.set(s)
 try:
  old=lambda n:read_git_bytes(R,base,n)
  oldpaths=set(subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines())
  changed={e['path']for e in p['files']};formal={n for n in changed if n=='ReasLib.lean'or n.startswith('ReasLib/')};assert len(changed)==2 and len(formal)==1
  for e in p['files']:
   assert sha(R/e['path'])==e['candidate_sha256']
   assert e['before_sha256']==(hashlib.sha256(old(e['path'])).hexdigest()if e['path']in oldpaths else None)
  allowed=changed|{'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']}
  assert all((R/n).read_bytes()==old(n)for n in oldpaths-allowed),'Unplanned edit, historical guard change or README edit'
  paths={'ReasLib.lean'}|{str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')};oldformal={n for n in oldpaths if n=='ReasLib.lean'or n.startswith('ReasLib/')and n.endswith('.lean')};assert len(paths)==374 and paths==oldformal
  for n in formal:
   text=(R/n).read_text();assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',text);assert not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',text,re.M);assert not re.search(r'^\s*(?:public\s+)?import\s+.*(?:experiment|Recovery)',text,re.M)
   assert text.startswith('/-\nCopyright (c) ')and 'Chenyi Li'in text[:text.index('-/')]
   prior_text=old(n).decode();extra='import Mathlib.Topology.MetricSpace.Sequences\n';assert text.count(extra)==1;text=text.replace(extra,'',1)
   tag='/-- A convergent forward-backward orbit';tag_new='/-- Input and output sequences';tag_cluster='/-- Every finite-valued cluster point'
   before=prior_text[:prior_text.index(tag)];assert text[:text.index(tag_new)]==before
   oldblock=prior_text[prior_text.index(tag):];h=oldblock[:oldblock.index(' := by')];assert text.count(h)==1
   actual_old=text[text.index(h)+len(h):text.index(tag_cluster)].strip()
   assert actual_old==""":= by
  exact hf.proximal_gradient_critical_of_tendsto_pair_ereal hm ht hz
    ((tendsto_add_atTop_iff_nat 1).mpr hz) hg hfinite hp"""
   expected=oldblock[oldblock.index(' := by')+len(' := by'):].replace('  have hzn : Tendsto (fun n => z (n+1)) atTop (𝓝 p) := (tendsto_add_atTop_iff_nat 1).mpr hz\n','')
   for u,v in [('z (n+N+1)','y (n+N)'),('z (n+1)','y n'),('z (n+N)','x (n+N)'),('z n','x n')]:expected=expected.replace(u,v)
   expected=re.sub(r'\bhzn\b','hy',expected);expected=re.sub(r'\bhz\b','hx',expected)
   pair=text[text.index(tag_new):text.index(tag)];actual=pair[pair.index(' := by')+len(' := by'):];assert actual.strip()==expected.strip(),'Old proof mathematics was not faithfully transferred to pair core'

  assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
  ctx=read('experiment/optlib-merge/docs/architecture-023-validation.json');inputs=json.loads(checked(ctx['consumer_context']).read_text())['inputs'];external={n:h for n,h in inputs.items()if n.startswith('.lake/packages/')};assert all(sha(R/n)==h for n,h in external.items());assert set(external)=={str(f.relative_to(R))for f in(R/'.lake/packages').rglob('*.lean')}
  baseline=read('experiment/optlib-merge/runtime/ereal-cluster-032/baseline-validation.json');assert baseline==json.loads(old('experiment/optlib-merge/docs/ereal-transport-031-validation.json'))and baseline['result']=='passed'
  before=read('experiment/optlib-merge/runtime/ereal-cluster-032/before-exports.json');after=read('experiment/optlib-merge/runtime/ereal-cluster-032/after-exports.json');a={e['name']:e for e in after};b={e['name']:e for e in before};assert len(b)==5 and len(a)==7 and set(b)<=set(a)
  assert set(a)-set(b)==set(p['new_public_theorems'])and len(p['new_public_theorems'])==2
  from canonical_api_model import alpha_function
  alpha=alpha_function(R)
  for n,e in b.items():
   assert e['owner']==a[n]['owner']and e['is_theorem']==a[n]['is_theorem']and alpha(e['type_expr'])==alpha(a[n]['type_expr'])
   if e['value_expr']is not None:assert alpha(e['value_expr'])==alpha(a[n]['value_expr'])
  assert sum(not e['is_theorem']for e in before)==sum(not e['is_theorem']for e in after)==0
  assert all(a[n]['is_theorem']for n in set(a)-set(b))
  for e in after:assert set(e['axioms'])<={'propext','Classical.choice','Quot.sound'}and '_private.'not in e['type_expr']and 'sorryAx'not in e['type_expr']
  records=read('experiment/optlib-merge/runtime/ereal-cluster-032/compile-results.json');assert len(records)==56 and sum(e['kind']=='core'for e in records)==3
  for e in records+[read('experiment/optlib-merge/runtime/ereal-cluster-032/export-check.json')]:
   assert e['exit_code']==0 and sha(R/e['path'])==e['sha256']and sha(R/e['log'])==e['log_sha256']and e['command'][:3]==['lake','env','lean']and 'build'not in e['command']
   if 'compiled_source'in e:checked(e['compiled_source'])
  imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M);norm=lambda n:n.replace('«','').replace('»','')
  allpaths=paths|{str(f.relative_to(R))for d in ['Books','experiment/optlib-merge/tests']for f in(R/d).rglob('*.lean')};mods={n[:-5].replace('/','.'):n for n in allpaths};aff={n[:-5].replace('/','.')for n in changed}
  while True:
   ns=aff|{m for m,n in mods.items()if any(norm(d)in aff for d in imp.findall((R/n).read_text()))}
   if ns==aff:break
   aff=ns
  assert {e['path']for e in records}=={mods[m]for m in aff}
  sm=read('docs/integration/optlib/source-map.json');prior=json.loads(old('docs/integration/optlib/source-map.json'));marker=sm.pop('ereal_cluster_refinement');assert marker['revision_id']=='ereal-cluster-032'and len(sm['entries'])==815 and sm==prior
  policy=json.loads(checked(marker['continuous_refinement_policy']).read_text());assert policy['status']=='ACTIVE'and policy['local_only']and not policy['push_allowed']and policy['branch']=='optlib-merge'and policy['core_retention']['no_core_conclusion_removal_or_weakening']
  assert policy['quota']['used_percent_ceiling']==50 and policy['quota']['stop_new_proofs_at_used_percent']==48 and policy['quota']['no_active_reset_or_reset_card']
  for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']:
   path='experiment/optlib-merge/docs/'+n;x=read(path);assert x.pop('ereal_cluster_refinement')==marker and x==json.loads(old(path))
  for n in ['MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md','AGENTS.md']:
   text=(B/n).read_text();was=old('experiment/optlib-merge/'+n).decode();assert text.startswith(was)and 'ereal-cluster-032'in text[len(was):]
  effects=read('experiment/optlib-merge/docs/ereal-cluster-032-effects.json');assert effects['new_source_acceptances']==0 and effects['original_sources']==815 and effects['original_conclusions']==695 and effects['original_units']==439 and effects['new_public_theorems']==2 and effects['new_public_definitions']==0 and effects['no_core_content_reduction']and effects['existing_definition_bodies_preserved']==0 and not effects['trajectory_convergence_established']
  for kind in ['source-contract-review','canonical-api-review']:
   rev=read('experiment/optlib-merge/docs/batches/ereal-cluster-032-'+kind+'.json');assert rev['verdict']=='approved'and not rev['blocking_findings']
   for e in rev['reviewed_files']:checked(e)
  history=read('experiment/optlib-merge/runtime/ereal-cluster-032/historical-validation.json');assert {e['subject']for e in history}=={'expanded-and-refinement','copyright','bcd','polish','variable-bcd','ereal-stationarity','ereal-transport'}
  for e in history:assert e['result']=='passed'and e['isolated_git_index'];checked(e['log']);checked(e['snapshot'])
  result=dict(result='passed',revision_id='ereal-cluster-032',base_commit=base,plan=ref(D/'ereal-cluster-032-plan.json'),original_sources=815,original_conclusions=695,original_units=439,no_core_content_reduction=True,source_map_entries_unchanged=True,old_public_scope=5,new_public_scope=7,existing_full_types_alpha_exact=5,existing_definition_bodies_preserved=0,new_public_theorems=2,new_public_definitions=0,public_modules=374,unchanged_formal_modules_byte_exact=373,fresh_core_modules=3,consumers=53,compile=ref(RT/'compile-results.json'),exports=ref(RT/'after-exports.json'),history=ref(RT/'historical-validation.json'),effects=ref(D/'ereal-cluster-032-effects.json'),reviews=[ref(D/'batches'/('ereal-cluster-032-'+k+'.json'))for k in ['source-contract-review','canonical-api-review']],continuous_policy=marker['continuous_refinement_policy'],trajectory_convergence_established=False,cluster_existence_established=False,old_proof_reused_through_pair_core=True,readme_unchanged=True,historical_contracts_gates_and_guards_unchanged=True,local_only=True,pushed=False)
  if require_acceptance:
   cp=read('experiment/optlib-merge/docs/ereal-cluster-032-checkpoint.json');assert cp['status']=='accepted'and cp['validator']==ref(Path(__file__).resolve())and cp['validation']==ref(D/'ereal-cluster-032-validation.json')
  return result
 finally:_ACTIVE.reset(tok);s.close()
if __name__=='__main__':
 x=validate('--candidate'not in sys.argv);(D/'ereal-cluster-032-validation.json').write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n');print('PASS EReal032:3core/53consumers;5oldtypespreserved;2newtheorems;sharedpaircore;815sourcesunchanged')
