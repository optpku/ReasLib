"""Current acceptance for variable-step refinement029; historical guards remain immutable."""
from pathlib import Path
import json,re,hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/bcd-variable-029'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
read=lambda p:json.loads((R/p).read_text())
def checked(x):
 p=R/x['path'];assert sha(p)==x['sha256'],p;return p
def validate(require_acceptance=True):
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 p=read('experiment/optlib-merge/docs/bcd-variable-029-plan.json');base=p['base_commit'];assert base=='be2cacc005218fde46106ec048297a6bc06b1765'
 from git_reader import BlobSession,_ACTIVE,read_git_bytes
 s=BlobSession(R);tok=_ACTIVE.set(s)
 try:
  old=lambda n:read_git_bytes(R,base,n)
  oldpaths=set(subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines())
  changed={e['path']for e in p['files']};formal={n for n in changed if n=='ReasLib.lean'or n.startswith('ReasLib/')};assert len(changed)==3 and len(formal)==2
  for e in p['files']:
   assert sha(R/e['path'])==e['candidate_sha256']
   assert e['before_sha256']==(hashlib.sha256(old(e['path'])).hexdigest()if e['path']in oldpaths else None)
  allowed=changed|{'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']}
  assert all((R/n).read_bytes()==old(n)for n in oldpaths-allowed),'Unplanned edit, historical guard change or README edit'
  paths={'ReasLib.lean'}|{str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')};oldformal={n for n in oldpaths if n=='ReasLib.lean'or n.startswith('ReasLib/')and n.endswith('.lean')};assert len(paths)==374 and paths==oldformal
  for n in formal:
   text=(R/n).read_text();assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',text);assert not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',text,re.M);assert not re.search(r'^\s*(?:public\s+)?import\s+.*(?:experiment|Recovery)',text,re.M)
   assert text.startswith('/-\nCopyright (c) ')and 'Chenyi Li'in text[:text.index('-/')]
  assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
  ctx=read('experiment/optlib-merge/docs/architecture-023-validation.json');inputs=json.loads(checked(ctx['consumer_context']).read_text())['inputs'];external={n:h for n,h in inputs.items()if n.startswith('.lake/packages/')};assert all(sha(R/n)==h for n,h in external.items());assert set(external)=={str(f.relative_to(R))for f in(R/'.lake/packages').rglob('*.lean')}
  baseline=read('experiment/optlib-merge/runtime/bcd-variable-029/baseline-validation.json');assert baseline==json.loads(old('experiment/optlib-merge/docs/polish-028-validation.json'))and baseline['result']=='passed'
  before=read('experiment/optlib-merge/runtime/bcd-variable-029/before-exports.json');after=read('experiment/optlib-merge/runtime/bcd-variable-029/after-exports.json');a={e['name']:e for e in after};b={e['name']:e for e in before};assert len(b)==17 and len(a)==23 and set(b)<=set(a)
  assert set(a)-set(b)==set(p['new_public_theorems'])and len(p['new_public_theorems'])==6
  from canonical_api_model import alpha_function
  alpha=alpha_function(R)
  for n,e in b.items():assert e['owner']==a[n]['owner']and e['value_expr']==a[n]['value_expr']and alpha(e['type_expr'])==alpha(a[n]['type_expr'])
  for e in after:assert e['is_theorem']and set(e['axioms'])<={'propext','Classical.choice','Quot.sound'}and '_private.'not in e['type_expr']and 'sorryAx'not in e['type_expr']
  # Recheck the complete inherited old-type obligations without overwriting their accepted artifacts.
  for rev,count in [('027',2),('028',6)]:
   actual=read('experiment/optlib-merge/runtime/bcd-variable-029/inherited-'+rev+'-recoveries.json');prior=read('experiment/optlib-merge/runtime/'+('bcd-027'if rev=='027'else'polish-028')+'/old-type-recoveries.json');assert len(actual)==len(prior)==count
   for x,y in zip(actual,prior):
    key='name'if rev=='027'else'source_name'
    assert x[key]==y[key]and x['axioms']==y['axioms']and alpha(x['type_expr'])==alpha(y['type_expr'])
  records=read('experiment/optlib-merge/runtime/bcd-variable-029/compile-results.json');assert len(records)==73 and sum(e['kind']=='core'for e in records)==7
  for e in records+[read('experiment/optlib-merge/runtime/bcd-variable-029/export-check.json')]:
   assert e['exit_code']==0 and sha(R/e['path'])==e['sha256']and sha(R/e['log'])==e['log_sha256']and e['command'][:3]==['lake','env','lean']and 'build'not in e['command']
   if 'compiled_source'in e:checked(e['compiled_source'])
  imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M);norm=lambda n:n.replace('«','').replace('»','')
  allpaths=paths|{str(f.relative_to(R))for d in ['Books','experiment/optlib-merge/tests']for f in(R/d).rglob('*.lean')};mods={n[:-5].replace('/','.'):n for n in allpaths};aff={n[:-5].replace('/','.')for n in changed}
  while True:
   ns=aff|{m for m,n in mods.items()if any(norm(d)in aff for d in imp.findall((R/n).read_text()))}
   if ns==aff:break
   aff=ns
  assert {e['path']for e in records}=={mods[m]for m in aff}
  sm=read('docs/integration/optlib/source-map.json');prior=json.loads(old('docs/integration/optlib/source-map.json'));marker=sm.pop('variable_bcd_refinement');assert marker['revision_id']=='bcd-variable-029'and len(sm['entries'])==815
  affected=[]
  for e,prev in zip(sm['entries'],prior['entries']):
   assert e['id']==prev['id']
   if e['id']in p['source_ids']:
    assert e['current_mathematical_destination'].pop('refinement_revision')=='bcd-variable-029'
    e['current_mathematical_destination']['refinement_revision']=prev['current_mathematical_destination']['refinement_revision'];affected.append(e['id'])
   assert e==prev
  assert len(affected)==53 and sm==prior
  for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']:
   path='experiment/optlib-merge/docs/'+n;x=read(path);assert x.pop('variable_bcd_refinement')==marker and x==json.loads(old(path))
  for n in ['MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md','AGENTS.md']:
   text=(B/n).read_text();was=old('experiment/optlib-merge/'+n).decode();assert text.startswith(was)and 'bcd-variable-029'in text[len(was):]
  effects=read('experiment/optlib-merge/docs/bcd-variable-029-effects.json');assert effects['new_source_acceptances']==0 and effects['original_sources']==815 and effects['original_conclusions']==695 and effects['original_units']==439 and effects['new_public_theorems']==6 and effects['new_public_definitions']==0 and effects['variable_step_terminal_convergence_claimed']
  for kind in ['source-contract-review','canonical-api-review']:
   rev=read('experiment/optlib-merge/docs/batches/bcd-variable-029-'+kind+'.json');assert rev['verdict']=='approved'and not rev['blocking_findings']
   for e in rev['reviewed_files']:checked(e)
  history=read('experiment/optlib-merge/runtime/bcd-variable-029/historical-validation.json');assert {e['subject']for e in history}=={'expanded-and-refinement','copyright','bcd','polish'}
  for e in history:assert e['result']=='passed'and e['isolated_git_index'];checked(e['log']);checked(e['snapshot'])
  result=dict(result='passed',revision_id='bcd-variable-029',base_commit=base,plan=ref(D/'bcd-variable-029-plan.json'),original_sources=815,original_conclusions=695,original_units=439,public_modules=374,old_public_scope=17,new_public_scope=23,new_public_theorems=6,new_public_definitions=0,existing_full_types_alpha_exact=17,inherited_complete_old_type_certificates=8,fresh_core_modules=7,consumers=66,compile=ref(RT/'compile-results.json'),exports=ref(RT/'after-exports.json'),history=ref(RT/'historical-validation.json'),effects=ref(D/'bcd-variable-029-effects.json'),reviews=[ref(D/'batches'/('bcd-variable-029-'+k+'.json'))for k in ['source-contract-review','canonical-api-review']],variable_step_finite_length_and_same_point_critical_convergence=True,readme_unchanged=True,historical_contracts_gates_and_guards_unchanged=True,local_only=True,pushed=False)
  if require_acceptance:
   cp=read('experiment/optlib-merge/docs/bcd-variable-029-checkpoint.json');assert cp['status']=='accepted'and cp['validator']==ref(Path(__file__).resolve())and cp['validation']==ref(D/'bcd-variable-029-validation.json')
  return result
 finally:_ACTIVE.reset(tok);s.close()
if __name__=='__main__':
 x=validate('--candidate'not in sys.argv);(D/'bcd-variable-029-validation.json').write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n');print('PASS bcd-variable-029:7core/66consumers;17oldtypesexact;6newtheorems;variableKLconvergence;815sourcespreserved')
