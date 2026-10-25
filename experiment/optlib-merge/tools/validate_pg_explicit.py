"""Strict explicit PG rate strengthening041 delta acceptance; historical guards stay frozen."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
from canonical_api_model import alpha_function
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/pg-explicit-041'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads((R/p).read_text())
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
def checked(e):
 p=R/e['path'];assert sha(p)==e['sha256'],p;return p
def validate(candidate=True):
 p=read('experiment/optlib-merge/docs/pg-explicit-041-plan.json');base=p['base_commit'];old=lambda n:subprocess.check_output(['git','show',base+':'+n],cwd=R)
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 file=R/p['path'];prior=old(p['path']).decode();tr=p['transformation'];expected=prior
 for k in ['header','block','final']:
  assert expected.count(tr['old_'+k])==1;expected=expected.replace(tr['old_'+k],tr['new_'+k],1)
 assert file.read_text()==expected and sha(file)==p['candidate_sha256']and hashlib.sha256(prior.encode()).hexdigest()==p['before_sha256']
 assert p['strengthened_public_theorem']=='is_l_smooth_on.proximal_gradient_geometric_rate_ereal'
 assert not p['new_public_theorems']and not p['new_private_mathematical_helpers']
 assert checked(p['consumer']).read_bytes()==(RT/'ConsumerDraft.lean').read_bytes()
 assert checked(p['recovery']).read_bytes()==(RT/'RecoveryDraft.lean').read_bytes()
 for e in [p['consumer'],p['recovery']]:
  ct=checked(e).read_text();assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',ct);assert not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',ct,re.M);assert 'import all'not in ct
 assert 'actual_nonterminating_PG_normdual'in p['consumer_cases']
 oldtest=old(p['consumer']['path']).decode();assert checked(p['consumer']).read_text()==oldtest.replace(p['old_consumer_witness'],p['new_consumer_witness'],1)
 oldpaths=set(subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines())
 formal={'ReasLib.lean'}|{str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')};oldformal={n for n in oldpaths if n=='ReasLib.lean'or n.startswith('ReasLib/')and n.endswith('.lean')};assert formal==oldformal and len(formal)==377
 for n in formal:
  # Accepted unchanged modules are bound byte-for-byte to the baseline. Their English
  # comments are not new proof input; scan the sole changed owner without exemptions.
  if n!=p['path']:
   assert(R/n).read_bytes()==old(n),n
   continue
  t=(R/n).read_text();assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',t);assert not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',t,re.M)
 allowed={p['path'],p['consumer']['path'],'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']}
 for n in oldpaths-allowed:assert(R/n).read_bytes()==old(n),n
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
 assert(R/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.30.0'
 ctx=read('experiment/optlib-merge/docs/architecture-023-validation.json');inp=json.loads(checked(ctx['consumer_context']).read_text())['inputs'];ext={n:h for n,h in inp.items()if n.startswith('.lake/packages/')};assert all(sha(R/n)==h for n,h in ext.items());assert set(ext)=={str(f.relative_to(R))for f in(R/'.lake/packages').rglob('*.lean')}
 receipt=read('experiment/optlib-merge/runtime/pg-explicit-041/baseline-receipt.json');assert receipt['base_commit']==base
 for k in ['checkpoint','validation']:assert checked(receipt[k]).read_bytes()==old(receipt[k]['path'])
 cp=json.loads(checked(receipt['checkpoint']).read_text());assert cp['status']=='accepted'and cp['validation']==receipt['validation']
 hist=RT/'historical-validation.json';assert hist.read_bytes()==(R/'experiment/optlib-merge/runtime/pg-rates-040/historical-validation.json').read_bytes()
 pv=json.loads(checked(receipt['validation']).read_text());assert sha(hist)==pv['history']['sha256'];checked(pv['history']);checked(pv['after_exports'])
 def record(e):
  checked(e);assert sha(R/e['log'])==e['log_sha256']and e['exit_code']==0
  checked(e['compiled_source'])
  assert e['command'][:3]==['lake','env','lean']and e['command'][-1]==e['compiled_source']['path']
  if '-o'in e['command']:assert e['command']==['lake','env','lean','-o',str(R/'.lake/build/lib/lean'/Path(e['path']).with_suffix('.olean')),e['compiled_source']['path']]
  assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',(R/e['log']).read_text())
 # Baseline compilation refers to the exact previous source, not current bytes.
 bc=read('experiment/optlib-merge/runtime/pg-explicit-041/baseline-compile.json');assert bc['path']==p['path']and bc['sha256']==p['before_sha256']and bc['exit_code']==0;assert sha(R/bc['log'])==bc['log_sha256'];assert bc['compiled_source']==dict(path=p['path'],sha256=p['before_sha256']);assert bc['command']==['lake','env','lean','-o',str(R/'.lake/build/lib/lean'/Path(p['path']).with_suffix('.olean')),p['path']]
 trusted=checked(p['trusted_exporter']);prevcp=json.loads(old('experiment/optlib-merge/docs/pg-rates-040-checkpoint.json'));prevval=json.loads(old(prevcp['validation']['path']));prevreview=json.loads(old(next(e['path']for e in prevval['reviews']if e['path'].endswith('source-contract-review.json'))));prevcheck=next(e for e in prevreview['reviewed_files']if e['path'].endswith('/after-export-check.json'));assert checked(json.loads(checked(prevcheck).read_text())).read_bytes()==trusted.read_bytes()
 before=read('experiment/optlib-merge/runtime/pg-explicit-041/before-exports.json');after=read('experiment/optlib-merge/runtime/pg-explicit-041/after-exports.json')
 for tag in ['before','after']:
  x=read('experiment/optlib-merge/runtime/pg-explicit-041/'+tag+'-export-check.json');assert x['exit_code']==0 and x['base_commit']==base and x['owner_source']==dict(path=p['path'],sha256=p['before_sha256']if tag=='before'else p['candidate_sha256'])
  assert x['command']==['lake','env','lean',x['path']]and x['compiled_source']==dict(path=x['path'],sha256=x['sha256']);assert sha(R/x['log'])==x['log_sha256']
  src=trusted.read_text();k=src.index('import Lean');src='module\nimport all '+p['owner']+'\n'+src[k:];src=src.replace('    if n.toString.startsWith "_private." then continue\n','');k=src.index('    if !(#[');j=src.index(' : Array String)',k);src=src[:k]+'    if !(#['+json.dumps(p['owner'])+']'+src[j:];src=(src if '("level_params"'in src else src.replace('("name",toJson n.toString),','("name",toJson n.toString),("level_params",toJson (ci.levelParams.map Name.toString)),'));src=re.sub(r'IO.FS.writeFile "[^"]+"','IO.FS.writeFile "experiment/optlib-merge/runtime/pg-explicit-041/'+tag+'-exports.json"',src);assert checked(x).read_text()==src
 b={e['name']:e for e in before};a={e['name']:e for e in after};assert len(b)==len(before)and len(a)==len(after)and set(b)<=set(a),'No old constant may disappear silently'
 assert set(a)==set(b),'No new or removed declaration names'
 recovery=read('experiment/optlib-merge/runtime/pg-explicit-041/recovery-exports.json');assert recovery['is_theorem']and recovery['name']==p['recovery_contract_name']and set(recovery['axioms'])<={'propext','Classical.choice','Quot.sound'}
 recheck=read('experiment/optlib-merge/runtime/pg-explicit-041/recovery-export-check.json');record(recheck)
 assert recheck['recovery_source']==p['recovery']and recheck['base_commit']==base and recheck['command']==['lake','env','lean',recheck['path']]
 assert checked(recheck).read_text()=='import experiment.«optlib-merge».tests.PGExplicitRateRecovery\nimport Lean\nopen Lean Elab Command Meta\nrun_cmd liftTermElabM do\n  let ci ← getConstInfo ``OptlibRecovery.PGExplicitRate.old_geometric_contract\n  let axioms ← collectAxioms ``OptlibRecovery.PGExplicitRate.old_geometric_contract\n  IO.FS.writeFile "experiment/optlib-merge/runtime/pg-explicit-041/recovery-exports.json"\n    (Json.mkObj [("name",toJson ci.name.toString),("type_expr",toJson (reprStr ci.type)),("level_params",toJson (ci.levelParams.map Name.toString)),("axioms",toJson (axioms.map Name.toString)),("is_theorem",toJson ci.isTheorem)]).pretty\n'
 alpha=alpha_function(R)
 for name,e in b.items():
  z=a[name];assert e['owner']==z['owner']==p['owner']and e['is_theorem']==z['is_theorem']and e['level_params']==z['level_params']
  if name==p['strengthened_public_theorem']:
   assert alpha(e['type_expr'])==alpha(recovery['type_expr'])and e['level_params']==recovery['level_params']
  else:assert alpha(e['type_expr'])==alpha(z['type_expr']),name
  assert (e['value_expr']is None)==(z['value_expr']is None)
  if e['value_expr']is not None:assert alpha(e['value_expr'])==alpha(z['value_expr']),name
  assert set(e['axioms'])==set(z['axioms'])<={'propext','Classical.choice','Quot.sound'},name
  assert 'sorryAx'not in z['type_expr']and 'sorryAx'not in(z['value_expr']or'')
 effects=read('experiment/optlib-merge/docs/pg-explicit-041-effects.json');assert all(checked(e)for e in effects['evidence'].values());marker=read('experiment/optlib-merge/docs/merge-list.json')['pg_explicit_refinement']
 assert marker['plan']==ref(D/'pg-explicit-041-plan.json')and marker['effects']==ref(D/'pg-explicit-041-effects.json')
 for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']:
  x=read('experiment/optlib-merge/docs/'+n);assert x.pop('pg_explicit_refinement')==marker and x==json.loads(old('experiment/optlib-merge/docs/'+n))
 sm=read('docs/integration/optlib/source-map.json');sm0=json.loads(old('docs/integration/optlib/source-map.json'));assert sm.pop('pg_explicit_refinement')==marker
 assert len(sm['entries'])==815 and sm==sm0,'All original source-map rows must remain unchanged'
 for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']:
  text=(B/n).read_text();pr=old('experiment/optlib-merge/'+n).decode();assert text.startswith(pr)and 'pg-explicit-041'in text[len(pr):]
 records=read('experiment/optlib-merge/runtime/pg-explicit-041/compile-results.json')
 formal_paths=list(formal);tests=[str(f.relative_to(R))for d in ['Books','experiment/optlib-merge/tests']for f in(R/d).rglob('*.lean')];mods={f[:-5].replace('/','.'):f for f in formal_paths+tests};imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M);deps={m:{n.replace('«','').replace('»','')for n in imp.findall((R/f).read_text())}&set(mods)for m,f in mods.items()};aff={p['owner']}
 while True:
  ns=aff|{m for m in mods if deps[m]&aff}
  if ns==aff:break
  aff=ns
 assert len(records)==len(aff)and{e['path']for e in records}=={mods[m]for m in aff}
 done=set()
 for e in records:
  m=e['path'][:-5].replace('/','.');assert deps[m]&aff<=done;done.add(m);record(e)
  assert e['kind']==('core'if e['path']in formal else 'consumer')
  source=R/e['compiled_source']['path'];original=R/e['path'];expected=original.read_text()
  if original.name in ['BCDCanonicalRecovery.lean','Polish028Recovery.lean']:expected=expected.replace('runtime/bcd-027/old-type-recoveries.json','runtime/pg-explicit-041/inherited-027-recoveries.json').replace('runtime/polish-028/old-type-recoveries.json','runtime/pg-explicit-041/inherited-028-recoveries.json')
  assert source.read_text()==expected
 assert effects['owner_constants_before']==len(b)and effects['owner_constants_after']==len(a)and effects['full_types_exact']==len(b)-1 and effects['full_old_types_recovered']==1and effects['non_theorem_bodies_retained']==sum(e['value_expr']is not None for e in a.values())
 assert effects['new_public_theorems']==effects['new_private_helpers']==effects['new_definitions']==effects['new_compiler_helpers']==0 and effects['strengthened_interfaces']==1
 for key,suffix in [('canonical','canonical-api-review'),('source','source-contract-review')]:
  q=read('experiment/optlib-merge/docs/batches/pg-explicit-041-'+suffix+'.json');assert q['verdict']=='approved'and not q['blocking_findings']and q['base_commit']==base
  assert all(checked(e)for e in q['reviewed_files'])
  assert ref(file)in q['reviewed_files']and ref(D/'pg-explicit-041-plan.json')in q['reviewed_files']
 out=dict(result='passed',revision_id='pg-explicit-041',base_commit=base,plan=ref(D/'pg-explicit-041-plan.json'),original_sources=815,original_conclusions=695,original_auxiliary_data=120,original_units=439,admm_private_source_obligations_preserved=168,no_core_content_reduction=True,owner_constants_before=len(b),owner_constants_after=len(a),full_types_exact=len(b)-1,full_old_types_recovered=1,non_theorem_bodies_retained=sum(e['value_expr']is not None for e in a.values()),new_public_theorems=0,new_definitions=0,new_private_helpers=0,strengthened_interfaces=1,new_compiler_helpers=0,formal_modules=377,unchanged_formal_modules_byte_exact=376,core_checks=sum(e['kind']=='core'for e in records),consumer_checks=sum(e['kind']=='consumer'for e in records),compile=ref(RT/'compile-results.json'),before_exports=ref(RT/'before-exports.json'),after_exports=ref(RT/'after-exports.json'),effects=ref(D/'pg-explicit-041-effects.json'),baseline=ref(RT/'baseline-receipt.json'),history=ref(hist),reviews=[ref(D/'batches'/('pg-explicit-041-'+k+'.json'))for k in ['source-contract-review','canonical-api-review']],readme_unchanged=True,local_only=True,pushed=False)
 if not candidate:
  cp=read('experiment/optlib-merge/docs/pg-explicit-041-checkpoint.json');assert cp['status']=='accepted'and cp['validation']==ref(D/'pg-explicit-041-validation.json')and cp['validator']==ref(Path(__file__).resolve())
 return out
if __name__=='__main__':
 result=validate('--candidate'in sys.argv);(D/'pg-explicit-041-validation.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');print('PASS PG041:',result['full_types_exact'],'oldtypes exact+1 fullyrecovered,815source rows intact,',result['core_checks'],'core/',result['consumer_checks'],'consumers;explicit mu(T,L),no new names/core reduction')
