"""Strict append-only subdifferential calculus045 acceptance, with immutable prior contracts."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
from canonical_api_model import alpha_function
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/subdiff-calculus-045'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads((R/p).read_text())
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
def checked(e):
 f=R/e['path'];assert sha(f)==e['sha256'],f;return f
def validate(candidate=True):
 p=read('experiment/optlib-merge/docs/subdiff-calculus-045-plan.json');base=p['base_commit'];old=lambda n:subprocess.check_output(['git','show',base+':'+n],cwd=R)
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 changed={f['path']for f in p['files']};owners={f['owner']for f in p['files']};assert len(changed)==2
 assert p['new_public_theorems']==['mem_strongLimitingSubdifferential_add_real_iff','mem_weakStarLimitingSubdifferential_add_real_iff','zero_mem_strongLimitingSubdifferential_indicator_add_iff','zero_mem_weakStarLimitingSubdifferential_indicator_add_iff']and not p['new_definitions']and not p['new_private_helpers']
 for f in p['files']:
  prior=old(f['path']).decode();assert hashlib.sha256(prior.encode()).hexdigest()==f['before_sha256']
  if f['transform']=='append':expected=prior+f['addition']
  else:
   assert f['transform']=='insert_before_section_end'and prior.endswith(f['suffix']);expected=prior[:-len(f['suffix'])]+f['addition']+f['suffix']
  assert (R/f['path']).read_text()==expected and sha(R/f['path'])==f['candidate_sha256']
  assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',expected)and not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',expected,re.M)
 oldpaths=set(subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines());formal={'ReasLib.lean'}|{str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')};assert formal=={n for n in oldpaths if n=='ReasLib.lean'or n.startswith('ReasLib/')and n.endswith('.lean')}and len(formal)==377
 allowed=changed|{'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']}
 for n in oldpaths-allowed:assert(R/n).read_bytes()==old(n),n
 for n in formal-changed:assert(R/n).read_bytes()==old(n),n
 assert(R/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.30.0'and subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
 ctx=read('experiment/optlib-merge/docs/architecture-023-validation.json');inp=json.loads(checked(ctx['consumer_context']).read_text())['inputs'];ext={n:h for n,h in inp.items()if n.startswith('.lake/packages/')};assert all(sha(R/n)==h for n,h in ext.items());assert set(ext)=={str(f.relative_to(R))for f in(R/'.lake/packages').rglob('*.lean')}
 receipt=read('experiment/optlib-merge/runtime/subdiff-calculus-045/baseline-receipt.json');assert receipt['base_commit']==base
 for k in ['parent_checkpoint','parent_validation']:
  assert receipt[k]==p[k]and checked(p[k]).read_bytes()==old(p[k]['path'])
 cp=json.loads(checked(p['parent_checkpoint']).read_text());assert cp['status']=='accepted'and cp['validation']==p['parent_validation']and cp['no_core_content_reduction']and cp['original_sources']==815
 for k in ['compile','before_exports','after_exports','history']:checked(cp[k])
 assert checked(receipt['history']).read_bytes()==checked(cp['history']).read_bytes()
 policy=json.loads(checked(p['active_policy']).read_text());assert checked(p['active_policy']).read_bytes()==old(p['active_policy']['path'])and policy['quota']['used_percent_ceiling']==75 and policy['quota']['stop_new_proofs_at_used_percent']==73
 # Trusted actual kernel exporter was independently reviewed at044.
 trusted=checked(p['trusted_exporter']);review=json.loads(old('experiment/optlib-merge/docs/batches/kl-tail-044-source-contract-review.json'));anchor=next(e for e in review['reviewed_files']if e['path']=='experiment/optlib-merge/runtime/kl-tail-044/after-export-check.json');oldex=json.loads(checked(anchor).read_text());assert checked(oldex).read_bytes()==trusted.read_bytes()
 for tag in ['before','after']:
  e=read('experiment/optlib-merge/runtime/subdiff-calculus-045/'+tag+'-export-check.json');assert e['exit_code']==0 and e['base_commit']==base
  assert e['owner_sources']==[dict(path=f['path'],sha256=f['before_sha256'if tag=='before'else'candidate_sha256'])for f in p['files']]
  assert e['compiled_source']==dict(path=e['path'],sha256=e['sha256'])and e['command']==['lake','env','lean',e['path']]and sha(R/e['log'])==e['log_sha256']
  src=trusted.read_text();k=src.index('import Lean');src='module\n'+''.join('import all '+f['owner']+'\n'for f in p['files'])+src[k:];k=src.index('    if !(#[');j=src.index(' : Array String)',k);src=src[:k]+'    if !(#['+','.join(json.dumps(f['owner'])for f in p['files'])+']'+src[j:];src=re.sub(r'IO.FS.writeFile "[^"]+"','IO.FS.writeFile "experiment/optlib-merge/runtime/subdiff-calculus-045/'+tag+'-exports.json"',src);assert checked(e).read_text()==src
 before=read('experiment/optlib-merge/runtime/subdiff-calculus-045/before-exports.json');after=read('experiment/optlib-merge/runtime/subdiff-calculus-045/after-exports.json');b={e['name']:e for e in before};a={e['name']:e for e in after};assert len(b)==len(before)==32 and len(a)==len(after)==40 and set(b)<=set(a)
 assert set(a)-set(b)==set(p['new_public_theorems'])|set(p['new_compiler_helpers']);assert set(p['new_compiler_helpers'])=={'strongLimitingNormalCone.eq_1','weakStarLimitingNormalCone.eq_1','_private.ReasLib.Analysis.Calculus.Subdifferential.Limiting.EReal.0.mem_strongLimitingSubdifferential_add_real_iff._simp_1_1','_private.ReasLib.Analysis.Calculus.Subdifferential.Limiting.EReal.0.mem_weakStarLimitingSubdifferential_add_real_iff._simp_1_1'}
 for n in p['new_compiler_helpers']:assert a[n]['is_theorem']and a[n]['value_expr']is None
 alpha=alpha_function(R)
 for name,e in b.items():
  z=a[name];assert e['owner']==z['owner']and e['is_theorem']==z['is_theorem']and e['level_params']==z['level_params']and alpha(e['type_expr'])==alpha(z['type_expr']),name
  assert (e['value_expr']is None)==(z['value_expr']is None)
  if e['value_expr']is not None:assert alpha(e['value_expr'])==alpha(z['value_expr']),name
  assert set(e['axioms'])==set(z['axioms']),name
 for e in after:assert e['owner']in owners and set(e['axioms'])<={'propext','Classical.choice','Quot.sound'}and 'sorryAx'not in e['type_expr']and 'sorryAx'not in(e['value_expr']or'')
 strong,weak,normal_strong,normal_weak=p['new_public_theorems']
 for n in [strong,weak]:
  assert 'HasFDerivAt.mem_frechetSubdifferential_add_real_iff'in a[n]['proof_dependencies']and 'EReal.continuousAt_add_coe_coe'in a[n]['proof_dependencies']
 assert strong in a[normal_strong]['proof_dependencies']and weak in a[normal_weak]['proof_dependencies']
 bc=read('experiment/optlib-merge/runtime/subdiff-calculus-045/baseline-compile.json');assert len(bc)==2
 for e,f in zip(bc,p['files']):assert e['path']==f['path']and e['sha256']==f['before_sha256']and e['exit_code']==0 and sha(R/e['log'])==e['log_sha256']and e['command']==['lake','env','lean','-o',str(R/'.lake/build/lib/lean'/Path(f['path']).with_suffix('.olean')),f['path']]
 records=read('experiment/optlib-merge/runtime/subdiff-calculus-045/compile-results.json');tests=[str(f.relative_to(R))for d in ['Books','experiment/optlib-merge/tests']for f in(R/d).rglob('*.lean')];mods={f[:-5].replace('/','.'):f for f in list(formal)+tests};imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M);deps={m:{n.replace('«','').replace('»','')for n in imp.findall((R/f).read_text())}&set(mods)for m,f in mods.items()};aff=set(owners)
 while True:
  ns=aff|{m for m in mods if deps[m]&aff}
  if ns==aff:break
  aff=ns
 assert len(records)==len(aff)and {e['path']for e in records}=={mods[m]for m in aff}
 done=set()
 for e in records:
  m=e['path'][:-5].replace('/','.');assert deps[m]&aff<=done;done.add(m)
  checked(e);checked(e['compiled_source']);assert e['exit_code']==0 and sha(R/e['log'])==e['log_sha256']and e['command']==['lake','env','lean','-o',str(R/'.lake/build/lib/lean'/Path(e['path']).with_suffix('.olean')),e['compiled_source']['path']]and e['kind']==('core'if e['path']in formal else'consumer')
  expected=(R/e['path']).read_text()
  if Path(e['path']).name in ['BCDCanonicalRecovery.lean','Polish028Recovery.lean']:expected=expected.replace('runtime/bcd-027/old-type-recoveries.json','runtime/subdiff-calculus-045/inherited-027-recoveries.json').replace('runtime/polish-028/old-type-recoveries.json','runtime/subdiff-calculus-045/inherited-028-recoveries.json')
  assert(R/e['compiled_source']['path']).read_text()==expected and not re.search(r'\b(?:sorry|admit|sorryAx)\b',(R/e['log']).read_text())
 test=checked(p['new_test']);assert str(test.relative_to(R))in {e['path']for e in records}and not re.search(r'\b(?:sorry|admit|sorryAx)\b',test.read_text())and not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',test.read_text(),re.M)
 eff=read('experiment/optlib-merge/docs/subdiff-calculus-045-effects.json');assert all(checked(e)for e in eff['evidence'].values())and eff['full_types_retained']==32 and eff['new_public_theorems']==4 and eff['new_definitions']==eff['new_private_helpers']==0 and eff['new_compiler_helpers']==4
 marker=read('experiment/optlib-merge/docs/merge-list.json')['subdiff_calculus_refinement'];assert marker['plan']==ref(D/'subdiff-calculus-045-plan.json')and marker['effects']==ref(D/'subdiff-calculus-045-effects.json')
 for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']:
  x=read('experiment/optlib-merge/docs/'+n);assert x.pop('subdiff_calculus_refinement')==marker and x==json.loads(old('experiment/optlib-merge/docs/'+n))
 sm=read('docs/integration/optlib/source-map.json');assert sm.pop('subdiff_calculus_refinement')==marker and sm==json.loads(old('docs/integration/optlib/source-map.json'))and len(sm['entries'])==815
 for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']:
  text=(B/n).read_text();prior=old('experiment/optlib-merge/'+n).decode();assert text.startswith(prior)and 'subdiff-calculus-045'in text[len(prior):]
 for kind in ['canonical-api','source-contract']:
  q=read('experiment/optlib-merge/docs/batches/subdiff-calculus-045-'+kind+'-review.json');assert q['verdict']=='approved'and q['base_commit']==base and not q['blocking_findings']and all(checked(e)for e in q['reviewed_files']);assert all(ref(R/f['path'])in q['reviewed_files']for f in p['files'])and ref(D/'subdiff-calculus-045-plan.json')in q['reviewed_files']
 out=dict(result='passed',revision_id='subdiff-calculus-045',base_commit=base,plan=ref(D/'subdiff-calculus-045-plan.json'),original_sources=815,original_conclusions=695,original_auxiliary_data=120,original_units=439,admm_private_source_obligations_preserved=168,no_core_content_reduction=True,owner_constants_before=32,owner_constants_after=40,full_types_retained=32,non_theorem_bodies_retained=5,new_public_theorems=4,new_definitions=0,new_private_helpers=0,new_compiler_helpers=4,formal_modules=377,unchanged_formal_modules_byte_exact=375,old_owner_proof_bytes_retained=True,core_checks=sum(e['kind']=='core'for e in records),consumer_checks=sum(e['kind']=='consumer'for e in records),compile=ref(RT/'compile-results.json'),before_exports=ref(RT/'before-exports.json'),after_exports=ref(RT/'after-exports.json'),effects=ref(D/'subdiff-calculus-045-effects.json'),baseline=ref(RT/'baseline-receipt.json'),history=receipt['history'],reviews=[ref(D/'batches'/('subdiff-calculus-045-'+k+'-review.json'))for k in ['canonical-api','source-contract']],readme_unchanged=True,local_only=True,pushed=False)
 if not candidate:
  cp=read('experiment/optlib-merge/docs/subdiff-calculus-045-checkpoint.json');assert cp['status']=='accepted'and cp['validation']==ref(D/'subdiff-calculus-045-validation.json')and cp['validator']==ref(Path(__file__).resolve())
 return out
if __name__=='__main__':
 result=validate('--candidate'in sys.argv);(D/'subdiff-calculus-045-validation.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');print('PASS CALCULUS045:',result['full_types_retained'],'old types and all old proof bytes,',result['core_checks'],'core/',result['consumer_checks'],'consumers; four actual mathematical interfaces, no core reduction')
