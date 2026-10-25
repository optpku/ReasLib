"""Current acceptance for refinement028; historical guards remain immutable."""
from pathlib import Path
import json,re,hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/polish-028'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
read=lambda p:json.loads((R/p).read_text())
def checked(x):
 p=R/x['path'];assert sha(p)==x['sha256'],p;return p
WEAKENED={'ADMM.IsOrbit.potential_descent','ADMM.IsOrbit.summable_residual_sq','ADMM.IsOrbit.summable_second_image_step_sq','BCD.IsOrbit.summable_step_squares','BCD.IsOrbit.summable_steps','BCD.IsOrbit.tendsto_critical'}
NEW_MODULES={'ReasLib/Analysis/Calculus/Subdifferential/Limiting/EReal.lean','ReasLib/Analysis/Calculus/NormalCone.lean','ReasLib/Optimization/Proximal/NonconvexEReal.lean','ReasLib/Optimization/Algorithms/ProximalGradient/ExtendedReal.lean'}
def validate(require_acceptance=True):
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 p=read('experiment/optlib-merge/docs/polish-028-plan.json');base=p['base_commit'];assert base=='541408cd4718e4dad5b9a73267686976d85b1f3e'
 from git_reader import BlobSession,_ACTIVE,read_git_bytes
 s=BlobSession(R);tok=_ACTIVE.set(s)
 try:
  old=lambda n:read_git_bytes(R,base,n)
  oldpaths=set(subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines())
  changed={e['path']for e in p['files']};formal={n for n in changed if n=='ReasLib.lean'or n.startswith('ReasLib/')};assert len(changed)==14 and len(formal)==9
  for e in p['files']:
   assert sha(R/e['path'])==e['candidate_sha256']
   assert e['before_sha256']==(hashlib.sha256(old(e['path'])).hexdigest()if e['path']in oldpaths else None)
  allowed=changed|{'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']}
  assert all((R/n).read_bytes()==old(n)for n in oldpaths-allowed),'Unplanned edit, historical guard change or README edit'
  paths={'ReasLib.lean'}|{str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')};oldformal={n for n in oldpaths if n=='ReasLib.lean'or n.startswith('ReasLib/')and n.endswith('.lean')};assert len(paths)==374 and paths-oldformal==NEW_MODULES and not oldformal-paths
  for n in formal:
   text=(R/n).read_text();assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',text);assert not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',text,re.M);assert not re.search(r'^\s*(?:public\s+)?import\s+.*(?:experiment|Recovery)',text,re.M)
   assert text.startswith('/-\nCopyright (c) ')and 'Chenyi Li'in text[:text.index('-/')]
  assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
  ctx=read('experiment/optlib-merge/docs/architecture-023-validation.json');inputs=json.loads(checked(ctx['consumer_context']).read_text())['inputs'];external={n:h for n,h in inputs.items()if n.startswith('.lake/packages/')};assert all(sha(R/n)==h for n,h in external.items());assert set(external)=={str(f.relative_to(R))for f in(R/'.lake/packages').rglob('*.lean')}
  baseline=read('experiment/optlib-merge/runtime/polish-028/baseline-validation.json');assert baseline==json.loads(old('experiment/optlib-merge/docs/bcd-027-validation.json'))and baseline['result']=='passed'
  before=read('experiment/optlib-merge/runtime/polish-028/before-exports.json');after=read('experiment/optlib-merge/runtime/polish-028/after-exports.json');a={e['name']:e for e in after};b={e['name']:e for e in before};assert len(b)==16 and len(a)==57 and set(b)<=set(a)
  assert {n for n in b if b[n]['type_expr']!=a[n]['type_expr']}==WEAKENED
  for n,e in b.items():assert e['owner']==a[n]['owner']and e['value_expr']==a[n]['value_expr']
  new=[e for e in after if e['name']not in b];helpers={n for n in a.keys()-b.keys()if '._proof_'in n or '.eq_'in n};assert len(helpers)==6
  assert len(new)==41 and sum(e['is_theorem']for e in new if e['name']not in helpers)==30 and len([e for e in new if not e['is_theorem']])==5
  for e in after:assert set(e['axioms'])<={'propext','Classical.choice','Quot.sound'}and '_private.'not in e['type_expr']and 'sorryAx'not in e['type_expr']
  from canonical_api_model import alpha_function
  alpha=alpha_function(R);rec=read('experiment/optlib-merge/runtime/polish-028/old-type-recoveries.json');assert len(rec)==6 and {e['source_name']for e in rec}==WEAKENED
  for e in rec:assert alpha(e['type_expr'])==alpha(b[e['source_name']]['type_expr'])and set(e['axioms'])<={'propext','Classical.choice','Quot.sound'}
  # Inherited027 old full-type certificate runs without touching accepted evidence.
  inherited=read('experiment/optlib-merge/runtime/polish-028/inherited-027-recoveries.json');prior_recovery=read('experiment/optlib-merge/runtime/bcd-027/old-type-recoveries.json');assert len(inherited)==len(prior_recovery)==2
  for actual,prior in zip(inherited,prior_recovery):assert actual['name']==prior['name']and actual['axioms']==prior['axioms']and alpha(actual['type_expr'])==alpha(prior['type_expr'])
  records=read('experiment/optlib-merge/runtime/polish-028/compile-results.json');assert len(records)==68 and sum(e['kind']=='core'for e in records)==9
  for e in records+[read('experiment/optlib-merge/runtime/polish-028/export-check.json')]:
   assert e['exit_code']==0 and sha(R/e['path'])==e['sha256']and sha(R/e['log'])==e['log_sha256']and e['command'][:3]==['lake','env','lean']and 'build'not in e['command']
   if 'compiled_source'in e:checked(e['compiled_source'])
  imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M);norm=lambda n:n.replace('«','').replace('»','')
  allpaths=paths|{str(f.relative_to(R))for d in ['Books','experiment/optlib-merge/tests']for f in(R/d).rglob('*.lean')};mods={n[:-5].replace('/','.'):n for n in allpaths};aff={n[:-5].replace('/','.')for n in changed}
  while True:
   ns=aff|{m for m,n in mods.items()if any(norm(d)in aff for d in imp.findall((R/n).read_text()))}
   if ns==aff:break
   aff=ns
  assert {e['path']for e in records}=={mods[m]for m in aff}
  sm=read('docs/integration/optlib/source-map.json');prior=json.loads(old('docs/integration/optlib/source-map.json'));marker=sm.pop('polish_refinement');assert marker['revision_id']=='polish-028'and len(sm['entries'])==815
  affected=[];private=[]
  for e,prev in zip(sm['entries'],prior['entries']):
   assert e['id']==prev['id']
   current=e.get('current_mathematical_destination',{});was=prev.get('current_mathematical_destination',{})
   if e['id']in {f'OPTLIB-{n:04d}'for n in range(240,293)}|{'OPTLIB-0099','OPTLIB-0163','OPTLIB-0166','OPTLIB-0239'}:
    assert current.pop('refinement_revision')=='polish-028';
    if 'refinement_revision'in was:current['refinement_revision']=was['refinement_revision']
    affected.append(e['id'])
   if current.get('formal_owner')=='ReasLib/Optimization/Algorithms/ADMM/Convex.lean':
    assert current['formal_owner_sha256']==sha(R/current['formal_owner'])and current.pop('proof_refinement')=='polish-028';current['proof_refinement']=was['proof_refinement'];current['formal_owner_sha256']=was['formal_owner_sha256'];private.append(e['id'])
   assert e==prev
  assert len(affected)==57 and len(private)==168 and sm==prior
  for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']:
   path='experiment/optlib-merge/docs/'+n;x=read(path);assert x.pop('polish_refinement')==marker and x==json.loads(old(path))
  for n in ['MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md','AGENTS.md']:
   text=(B/n).read_text();was=old('experiment/optlib-merge/'+n).decode();assert text.startswith(was)and 'polish-028'in text[len(was):]
  effects=read('experiment/optlib-merge/docs/polish-028-effects.json');assert effects['new_source_acceptances']==0 and effects['original_sources']==815 and effects['original_conclusions']==695 and effects['original_units']==439 and effects['new_public_theorems']==30 and effects['new_public_definitions']==5 and not effects['variable_step_terminal_convergence_claimed']
  for kind in ['source-contract-review','canonical-api-review']:
   rev=read('experiment/optlib-merge/docs/batches/polish-028-'+kind+'.json');assert rev['verdict']=='approved'and not rev['blocking_findings']
   for e in rev['reviewed_files']:checked(e)
  history=read('experiment/optlib-merge/runtime/polish-028/historical-validation.json');assert {e['subject']for e in history}=={'expanded-and-refinement','copyright','bcd'}
  for e in history:assert e['result']=='passed'and e['isolated_git_index'];checked(e['log']);checked(e['snapshot'])
  result=dict(result='passed',revision_id='polish-028',base_commit=base,plan=ref(D/'polish-028-plan.json'),original_sources=815,original_conclusions=695,original_units=439,public_modules=374,old_public_scope=16,new_public_scope=57,new_compiler_helpers=6,new_public_theorems=30,new_public_definitions=5,existing_types_exact=10,full_old_types_recovered=6,admm_private_source_obligations_preserved=168,fresh_core_modules=9,consumers=59,compile=ref(RT/'compile-results.json'),exports=ref(RT/'after-exports.json'),old_types=ref(RT/'old-type-recoveries.json'),history=ref(RT/'historical-validation.json'),effects=ref(D/'polish-028-effects.json'),reviews=[ref(D/'batches'/('polish-028-'+k+'.json'))for k in ['source-contract-review','canonical-api-review']],readme_unchanged=True,historical_contracts_gates_and_guards_unchanged=True,local_only=True,pushed=False)
  if require_acceptance:
   cp=read('experiment/optlib-merge/docs/polish-028-checkpoint.json');assert cp['status']=='accepted'and cp['validator']==ref(Path(__file__).resolve())and cp['validation']==ref(D/'polish-028-validation.json')
  return result
 finally:_ACTIVE.reset(tok);s.close()
if __name__=='__main__':
 x=validate('--candidate'not in sys.argv);(D/'polish-028-validation.json').write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n');print('PASS polish-028: 9core/59consumers;6fulloldtypes;30theorems+5definitions;815sourcespreserved')
