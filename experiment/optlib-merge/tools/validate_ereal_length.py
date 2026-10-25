"""Current acceptance for EReal KL finite length and same-point PG convergence036; historical guards remain immutable."""
from pathlib import Path
import json,re,hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/ereal-length-036'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
read=lambda p:json.loads((R/p).read_text())
def checked(x):
 p=R/x['path'];assert sha(p)==x['sha256'],p;return p
def validate(require_acceptance=True):
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 p=read('experiment/optlib-merge/docs/ereal-length-036-plan.json');base=p['base_commit'];assert base=='25776bf5c0ea4475b00345b9c5159abbd86ed504'
 from git_reader import BlobSession,_ACTIVE,read_git_bytes
 s=BlobSession(R);tok=_ACTIVE.set(s)
 try:
  old=lambda n:read_git_bytes(R,base,n)
  oldpaths=set(subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines())
  changed={e['path']for e in p['files']};formal={n for n in changed if n=='ReasLib.lean'or n.startswith('ReasLib/')};assert len(changed)==7 and len(formal)==6
  for e in p['files']:
   assert sha(R/e['path'])==e['candidate_sha256']
   assert e['before_sha256']==(hashlib.sha256(old(e['path'])).hexdigest()if e['path']in oldpaths else None)
  allowed=changed|{'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']}
  assert all((R/n).read_bytes()==old(n)for n in oldpaths-allowed),'Unplanned edit, historical guard change or README edit'
  paths={'ReasLib.lean'}|{str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')};oldformal={n for n in oldpaths if n=='ReasLib.lean'or n.startswith('ReasLib/')and n.endswith('.lean')};assert len(paths)==375 and paths==oldformal|{'ReasLib/Optimization/Algorithms/ProximalGradient/Convergence.lean'}
  for n in formal:
   text=(R/n).read_text();assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',text);assert not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',text,re.M);assert not re.search(r'^\s*(?:public\s+)?import\s+.*(?:experiment|Recovery)',text,re.M)
   assert text.startswith('/-\nCopyright (c) ')and 'Chenyi Li'in text[:text.index('-/')]
   if n not in oldpaths:
    assert n=='ReasLib/Optimization/Algorithms/ProximalGradient/Convergence.lean';assert '.toReal'not in text;continue
   prior_text=old(n).decode()
   if n=='ReasLib/Optimization.lean':
    extra='public import ReasLib.Optimization.Algorithms.ProximalGradient.Convergence\n';assert text.count(extra)==1;assert text.replace(extra,'',1)==prior_text
   elif n.endswith('/Uniform.lean'):
    a=prior_text.index('  have hscalar');b=prior_text.index('  have hconst',a);c=prior_text.index(' := by',a)+len(' := by')
    assert text==prior_text[:c]+'\n    exact (hKL x hx).hasKLAt_of_finite_band (hlevel x hx) hR hfinite_of_gt\n'+prior_text[b:]
   elif n.endswith('/ExtendedReal.lean'):
    tag='/-- A finite orbitwise lower bound';shared='/-- Uniformly small positive EReal';after='/-- With a finite lower energy bound'
    a=prior_text.index(tag);b=prior_text.index(after,a);op=prior_text[a:b];ea=op.index('  obtain ⟨r,hr,he⟩');eb=op.index('  have hbound');da=op.index('  have hdescent');db=op.index('  have hs :=')
    na=text.index(tag);nb=text.index(after,na);ns=text.index(shared)
    assert text[:ns]==prior_text[:a]and text[nb:]==prior_text[b:]
    assert text[na:nb]==op[:ea]+'  obtain ⟨r,μ,hr,hμ,hdescent⟩ :=\n    hf.proximal_gradient_sufficient_descent_ereal ht hupper hsmall hinit hbot hp\n'+op[eb:da]+op[db:]
    sp=text[ns:na];sb=sp.index(' := by')+len(' := by')
    assert sp[sb:].strip()==(op[ea:eb]+op[da:db]+'  exact ⟨r,μ,hr,hμ,hdescent⟩\n').strip(),'Descent mathematics not faithfully shared'
   else:
    assert text.startswith(prior_text),'Old complete definition/theorem/proof changed'
  beforeU=old('ReasLib/Analysis/KurdykaLojasiewicz/Uniform.lean').decode();ua=beforeU.index('  have hscalar');ub=beforeU.index('  have hconst',ua);uc=beforeU.index(' := by',ua)+len(' := by')
  assert beforeU[uc:ub].count('(hlevel x hx)')==1
  moved=beforeU[uc:ub].replace('hKL x hx','h').replace('(hlevel x hx)','hx').replace('hfinite_of_gt','hfinite')
  moved=moved.replace("ha'","hb'");moved=re.sub(r'\bha\b','hb',moved);moved=re.sub(r'\ba\b','b',moved);moved=moved.replace('ℓ','a')
  moved=''.join(line[2:]if line.startswith('  ')else line for line in moved.splitlines(keepends=True))
  added=(R/'ReasLib/Analysis/KurdykaLojasiewicz/Basic.lean').read_text()[len(old('ReasLib/Analysis/KurdykaLojasiewicz/Basic.lean').decode()):]
  actual=added[added.index(' := by')+len(' := by'):];assert actual.strip()==moved.strip(),'Finite-band KL proof not faithfully transported'

  assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
  ctx=read('experiment/optlib-merge/docs/architecture-023-validation.json');inputs=json.loads(checked(ctx['consumer_context']).read_text())['inputs'];external={n:h for n,h in inputs.items()if n.startswith('.lake/packages/')};assert all(sha(R/n)==h for n,h in external.items());assert set(external)=={str(f.relative_to(R))for f in(R/'.lake/packages').rglob('*.lean')}
  baseline=read('experiment/optlib-merge/runtime/ereal-length-036/baseline-validation.json');assert baseline==json.loads(old('experiment/optlib-merge/docs/ereal-kl-035-validation.json'))and baseline['result']=='passed'
  checked(baseline['exports']);checked(baseline['history'])
  receipt=read('experiment/optlib-merge/runtime/ereal-length-036/baseline-receipt.json')
  assert receipt['base_commit']==base and receipt['accepted_checkpoint_sha256']==hashlib.sha256(old('experiment/optlib-merge/docs/ereal-kl-035-checkpoint.json')).hexdigest()
  assert receipt['accepted_validation_sha256']==hashlib.sha256(old('experiment/optlib-merge/docs/ereal-kl-035-validation.json')).hexdigest()
  owners=p['old_math_owners']
  oldreview=json.loads(old('experiment/optlib-merge/docs/batches/ereal-kl-035-source-contract-review.json'))
  prior_export_check=next(e for e in oldreview['reviewed_files'] if e['path']=='experiment/optlib-merge/runtime/ereal-kl-035/export-check.json')
  trusted_check=json.loads(checked(prior_export_check).read_text());trusted_source=checked(trusted_check)
  src=trusted_source.read_text();k=src.index('import Lean');src='module\n'+''.join('import all '+m+'\n'for m in owners)+src[k:]
  k=src.index('    if !(#[');j=src.index(' : Array String)',k);src=src[:k]+'    if !(#['+','.join(json.dumps(m)for m in owners)+']'+src[j:]
  src=re.sub(r'IO.FS.writeFile "[^"]+"','IO.FS.writeFile "experiment/optlib-merge/runtime/ereal-length-036/before-exports.json"',src)
  be=read('experiment/optlib-merge/runtime/ereal-length-036/before-export-check.json')
  assert checked(be).read_text()==src and be['exit_code']==0 and be['base_commit']==base and be['command']==['lake','env','lean',be['path']]
  assert sha(R/be['log'])==be['log_sha256']
  assert be['owners_at_export']==[dict(path=m.replace('.','/')+'.lean',sha256=hashlib.sha256(old(m.replace('.','/')+'.lean')).hexdigest())for m in owners]
  assert receipt['before_export_check_sha256']==sha(R/'experiment/optlib-merge/runtime/ereal-length-036/before-export-check.json')
  assert receipt['before_exports_sha256']==sha(R/'experiment/optlib-merge/runtime/ereal-length-036/before-exports.json')
  nextowners=owners+[p['new_math_owner']];k=src.index('import Lean');after_src='module\n'+''.join('import all '+m+'\n'for m in nextowners)+src[k:]
  k=after_src.index('    if !(#[');j=after_src.index(' : Array String)',k);after_src=after_src[:k]+'    if !(#['+','.join(json.dumps(m)for m in nextowners)+']'+after_src[j:]
  assert (RT/'after-exports.lean').read_text()==after_src.replace('/before-exports.json','/after-exports.json')
  before=read('experiment/optlib-merge/runtime/ereal-length-036/before-exports.json');after=read('experiment/optlib-merge/runtime/ereal-length-036/after-exports.json');a={e['name']:e for e in after};b={e['name']:e for e in before};assert len(b)==19 and len(a)==24 and set(b)<=set(a)
  assert {'HasKLAt','HasKLAtEReal','IsCompact.exists_uniform_kl_inequality'}<=set(b)
  assert set(a)-set(b)==set(p['new_public_theorems'])|set(p['new_public_definitions'])and len(p['new_public_theorems'])==5 and p['new_public_definitions']==[]
  from canonical_api_model import alpha_function
  alpha=alpha_function(R)
  for n,e in b.items():
   assert e['owner']==a[n]['owner']and e['is_theorem']==a[n]['is_theorem']and alpha(e['type_expr'])==alpha(a[n]['type_expr'])
   if e['value_expr']is not None:assert alpha(e['value_expr'])==alpha(a[n]['value_expr'])
  assert sum(not e['is_theorem']for e in before)==sum(not e['is_theorem']for e in after)==2
  assert all(a[n]['is_theorem']for n in p['new_public_theorems'])and all(a[n]['is_theorem']for n in set(a)-set(b))
  for e in after:assert set(e['axioms'])<={'propext','Classical.choice','Quot.sound'}and '_private.'not in e['type_expr']and 'sorryAx'not in e['type_expr']
  records=read('experiment/optlib-merge/runtime/ereal-length-036/compile-results.json');assert len(records)==83 and sum(e['kind']=='core'for e in records)==9
  assert {e['path']for e in records if e['kind']=='core'}==set(p['expected_core_modules'])and {e['path']for e in records if e['kind']=='consumer'}==set(p['expected_consumers'])
  for e in records+[read('experiment/optlib-merge/runtime/ereal-length-036/export-check.json')]:
   assert e['exit_code']==0 and sha(R/e['path'])==e['sha256']and sha(R/e['log'])==e['log_sha256']and e['command'][:3]==['lake','env','lean']and 'build'not in e['command']
   if 'compiled_source'in e:checked(e['compiled_source'])
  imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M);norm=lambda n:n.replace('«','').replace('»','')
  allpaths=paths|{str(f.relative_to(R))for d in ['Books','experiment/optlib-merge/tests']for f in(R/d).rglob('*.lean')};mods={n[:-5].replace('/','.'):n for n in allpaths};aff={n[:-5].replace('/','.')for n in changed}
  while True:
   ns=aff|{m for m,n in mods.items()if any(norm(d)in aff for d in imp.findall((R/n).read_text()))}
   if ns==aff:break
   aff=ns
  assert {e['path']for e in records}=={mods[m]for m in aff}
  sm=read('docs/integration/optlib/source-map.json');prior=json.loads(old('docs/integration/optlib/source-map.json'));marker=sm.pop('ereal_length_refinement');assert marker['revision_id']=='ereal-length-036'and len(sm['entries'])==815 and sm==prior
  policy=json.loads(checked(marker['continuous_refinement_policy']).read_text());assert policy['status']=='ACTIVE'and policy['local_only']and not policy['push_allowed']and policy['branch']=='optlib-merge'and policy['core_retention']['no_core_conclusion_removal_or_weakening']
  assert policy['quota']['used_percent_ceiling']==50 and policy['quota']['stop_new_proofs_at_used_percent']==48 and policy['quota']['no_active_reset_or_reset_card']
  for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']:
   path='experiment/optlib-merge/docs/'+n;x=read(path);assert x.pop('ereal_length_refinement')==marker and x==json.loads(old(path))
  for n in ['MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md','AGENTS.md']:
   text=(B/n).read_text();was=old('experiment/optlib-merge/'+n).decode();assert text.startswith(was)and 'ereal-length-036'in text[len(was):]
  effects=read('experiment/optlib-merge/docs/ereal-length-036-effects.json');assert effects['new_source_acceptances']==0 and effects['original_sources']==815 and effects['original_conclusions']==695 and effects['original_units']==439 and effects['new_public_theorems']==5 and effects['new_public_definitions']==0 and effects['no_core_content_reduction']and effects['existing_definition_bodies_preserved']==2 and effects['trajectory_convergence_established']and effects['finite_length_established']and effects['same_limit_value_and_criticality']
  corr=json.loads(checked(effects['comment_only_correction']).read_text());oldcomment=checked(corr['original_source']).read_text();currentcomment=checked(corr['current_source']).read_text()
  assert oldcomment.count('steps admit finite real')==1 and oldcomment.replace('steps admit finite real','steps have finite real',1)==currentcomment
  prior_records=json.loads(checked(corr['prior_compile']).read_text());prior_by={e['path']:e for e in prior_records};current_by={e['path']:e for e in records}
  assert set(prior_by)==set(current_by)and [n for n in prior_by if prior_by[n]!=current_by[n]]==['ReasLib/Optimization/Algorithms/ProximalGradient/ExtendedReal.lean']
  assert prior_by['ReasLib/Optimization/Algorithms/ProximalGradient/ExtendedReal.lean']['sha256']==corr['original_source']['sha256']
  assert sha(checked(corr['prior_exports']))==sha(R/'experiment/optlib-merge/runtime/ereal-length-036/after-exports.json')
  for kind in ['source-contract-review','canonical-api-review']:
   rev=read('experiment/optlib-merge/docs/batches/ereal-length-036-'+kind+'.json');assert rev['verdict']=='approved'and not rev['blocking_findings']
   for e in rev['reviewed_files']:checked(e)
  history=read('experiment/optlib-merge/runtime/ereal-length-036/historical-validation.json');assert {e['subject']for e in history}=={'expanded-and-refinement','copyright','bcd','polish','variable-bcd','ereal-stationarity','ereal-transport'}
  assert history==read('experiment/optlib-merge/runtime/ereal-kl-035/historical-validation.json')
  assert sha(R/'experiment/optlib-merge/runtime/ereal-length-036/historical-validation.json')==baseline['history']['sha256']
  for e in history:assert e['result']=='passed'and e['isolated_git_index'];checked(e['log']);checked(e['snapshot'])
  result=dict(result='passed',revision_id='ereal-length-036',base_commit=base,plan=ref(D/'ereal-length-036-plan.json'),original_sources=815,original_conclusions=695,original_units=439,no_core_content_reduction=True,source_map_entries_unchanged=True,old_public_scope=19,new_public_scope=24,existing_full_types_alpha_exact=19,existing_definition_bodies_preserved=2,new_public_theorems=5,new_public_definitions=0,public_modules=375,new_mathematical_modules=1,unchanged_formal_modules_byte_exact=369,fresh_core_modules=9,consumers=74,compile=ref(RT/'compile-results.json'),exports=ref(RT/'after-exports.json'),history=ref(RT/'historical-validation.json'),effects=ref(D/'ereal-length-036-effects.json'),reviews=[ref(D/'batches'/('ereal-length-036-'+k+'.json'))for k in ['source-contract-review','canonical-api-review']],continuous_policy=marker['continuous_refinement_policy'],trajectory_convergence_established=True,cluster_existence_established=True,two_old_proofs_shared_faithfully=True,finite_length_established=True,same_limit_value_and_criticality=True,readme_unchanged=True,historical_contracts_gates_and_guards_unchanged=True,local_only=True,pushed=False)
  if require_acceptance:
   cp=read('experiment/optlib-merge/docs/ereal-length-036-checkpoint.json');assert cp['status']=='accepted'and cp['validator']==ref(Path(__file__).resolve())and cp['validation']==ref(D/'ereal-length-036-validation.json')
  return result
 finally:_ACTIVE.reset(tok);s.close()
if __name__=='__main__':
 x=validate('--candidate'not in sys.argv);(D/'ereal-length-036-validation.json').write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n');print('PASS EReal036:9core/74consumers;19oldtypes/2definitions;5theorems;KLlength/samepointnorm/value/critical;815sourcesunchanged')
