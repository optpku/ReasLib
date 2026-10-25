"""Strict proof-body-only ADMM038 delta acceptance; historical guards stay frozen."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
from canonical_api_model import alpha_function
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/admm-young-038'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads((R/p).read_text())
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
def checked(e):
 p=R/e['path'];assert sha(p)==e['sha256'],p;return p
def validate(candidate=True):
 p=read('experiment/optlib-merge/docs/admm-young-038-plan.json');base=p['base_commit'];old=lambda n:subprocess.check_output(['git','show',base+':'+n],cwd=R)
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 file=R/p['path'];prior=old(p['path']).decode();assert prior.count(p['old_proof'])==1
 assert file.read_text()==prior.replace(p['old_proof'],p['new_proof'],1)
 assert sha(file)==p['candidate_sha256']and hashlib.sha256(prior.encode()).hexdigest()==p['before_sha256']
 assert len(p['old_proof'].splitlines())==27 and len(p['new_proof'].splitlines())==7
 assert 'admm.htau.1'in p['new_proof']and 'two_mul_le_add_mul_sq'in p['new_proof']and 'real_inner_le_norm'in p['new_proof']
 archive=RT/'parser-correction-1';p0=json.loads((archive/'admm-young-038-plan.json').read_text());source0=(archive/'Convex.lean').read_text();assert source0==prior.replace(p0['old_proof'],p0['new_proof'],1);assert file.read_text()==source0.replace('(b := ‖A₁','(«b» := ‖A₁',1);assert "error: unexpected token ':='"in(archive/'compile-Convex.log').read_text();assert p['plan_version']==2
 oldpaths=set(subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines())
 formal={'ReasLib.lean'}|{str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')};oldformal={n for n in oldpaths if n=='ReasLib.lean'or n.startswith('ReasLib/')and n.endswith('.lean')};assert formal==oldformal and len(formal)==377
 for n in formal:
  # Accepted unchanged modules are bound byte-for-byte to the baseline. Their English
  # comments are not new proof input; scan the sole changed owner without exemptions.
  if n!=p['path']:
   assert(R/n).read_bytes()==old(n),n
   continue
  t=(R/n).read_text();assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',t);assert not re.search(r'^\s*(?:public\s+|private\s+)?axiom\b',t,re.M)
 allowed={p['path'],'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']}
 for n in oldpaths-allowed:assert(R/n).read_bytes()==old(n),n
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
 assert(R/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.30.0'
 ctx=read('experiment/optlib-merge/docs/architecture-023-validation.json');inp=json.loads(checked(ctx['consumer_context']).read_text())['inputs'];ext={n:h for n,h in inp.items()if n.startswith('.lake/packages/')};assert all(sha(R/n)==h for n,h in ext.items());assert set(ext)=={str(f.relative_to(R))for f in(R/'.lake/packages').rglob('*.lean')}
 receipt=read('experiment/optlib-merge/runtime/admm-young-038/baseline-receipt.json');assert receipt['base_commit']==base
 for k in ['checkpoint','validation']:assert checked(receipt[k]).read_bytes()==old(receipt[k]['path'])
 cp=json.loads(checked(receipt['checkpoint']).read_text());assert cp['status']=='accepted'and cp['validation']==receipt['validation']
 hist=RT/'historical-validation.json';assert hist.read_bytes()==(R/'experiment/optlib-merge/runtime/ereal-power-037/historical-validation.json').read_bytes()
 pv=json.loads(checked(receipt['validation']).read_text());assert sha(hist)==pv['history']['sha256'];checked(pv['history']);checked(pv['exports'])
 def record(e):
  checked(e);assert sha(R/e['log'])==e['log_sha256']and e['exit_code']==0
  checked(e['compiled_source'])
  assert e['command'][:3]==['lake','env','lean']and e['command'][-1]==e['compiled_source']['path']
  if '-o'in e['command']:assert e['command']==['lake','env','lean','-o',str(R/'.lake/build/lib/lean'/Path(e['path']).with_suffix('.olean')),e['compiled_source']['path']]
  assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',(R/e['log']).read_text())
 # Baseline compilation refers to the exact previous source, not current bytes.
 bc=read('experiment/optlib-merge/runtime/admm-young-038/baseline-compile.json');assert bc['path']==p['path']and bc['sha256']==p['before_sha256']and bc['exit_code']==0;assert sha(R/bc['log'])==bc['log_sha256'];assert bc['compiled_source']==dict(path=p['path'],sha256=p['before_sha256']);assert bc['command']==['lake','env','lean','-o',str(R/'.lake/build/lib/lean'/Path(p['path']).with_suffix('.olean')),p['path']]
 trusted=checked(p['trusted_exporter']);prevcp=json.loads(old('experiment/optlib-merge/docs/ereal-power-037-checkpoint.json'));prevval=json.loads(old(prevcp['validation']['path']));prevreview=json.loads(old(next(e['path']for e in prevval['reviews']if e['path'].endswith('source-contract-review.json'))));prevcheck=next(e for e in prevreview['reviewed_files']if e['path'].endswith('/export-check.json'));assert checked(json.loads(checked(prevcheck).read_text())).read_bytes()==trusted.read_bytes()
 before=read('experiment/optlib-merge/runtime/admm-young-038/before-exports.json');after=read('experiment/optlib-merge/runtime/admm-young-038/after-exports.json')
 for tag in ['before','after']:
  x=read('experiment/optlib-merge/runtime/admm-young-038/'+tag+'-export-check.json');assert x['exit_code']==0 and x['base_commit']==base and x['owner_source']==dict(path=p['path'],sha256=p['before_sha256']if tag=='before'else p['candidate_sha256'])
  assert x['command']==['lake','env','lean',x['path']]and x['compiled_source']==dict(path=x['path'],sha256=x['sha256']);assert sha(R/x['log'])==x['log_sha256']
  src=trusted.read_text();k=src.index('import Lean');src='module\nimport all '+p['owner']+'\n'+src[k:];src=src.replace('    if n.toString.startsWith "_private." then continue\n','');k=src.index('    if !(#[');j=src.index(' : Array String)',k);src=src[:k]+'    if !(#['+json.dumps(p['owner'])+']'+src[j:];src=src.replace('("name",toJson n.toString),','("name",toJson n.toString),("level_params",toJson (ci.levelParams.map Name.toString)),');src=re.sub(r'IO.FS.writeFile "[^"]+"','IO.FS.writeFile "experiment/optlib-merge/runtime/admm-young-038/'+tag+'-exports.json"',src);assert checked(x).read_text()==src
 b={e['name']:e for e in before};a={e['name']:e for e in after};assert len(b)==len(before)and len(a)==len(after)and set(a)==set(b),'No constant may disappear silently'
 alpha=alpha_function(R)
 for name,e in b.items():
  z=a[name];assert e['owner']==z['owner']==p['owner']and e['is_theorem']==z['is_theorem']and e['level_params']==z['level_params']
  assert alpha(e['type_expr'])==alpha(z['type_expr']),name
  assert (e['value_expr']is None)==(z['value_expr']is None)
  if e['value_expr']is not None:assert alpha(e['value_expr'])==alpha(z['value_expr']),name
  assert set(e['axioms'])==set(z['axioms'])<={'propext','Classical.choice','Quot.sound'},name
  assert 'sorryAx'not in z['type_expr']and 'sorryAx'not in(z['value_expr']or'')
 effects=read('experiment/optlib-merge/docs/admm-young-038-effects.json');assert all(checked(e)for e in effects['evidence'].values());marker=read('experiment/optlib-merge/docs/merge-list.json')['admm_young_refinement']
 assert marker['plan']==ref(D/'admm-young-038-plan.json')and marker['effects']==ref(D/'admm-young-038-effects.json')
 for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']:
  x=read('experiment/optlib-merge/docs/'+n);assert x.pop('admm_young_refinement')==marker and x==json.loads(old('experiment/optlib-merge/docs/'+n))
 sm=read('docs/integration/optlib/source-map.json');sm0=json.loads(old('docs/integration/optlib/source-map.json'));assert sm.pop('admm_young_refinement')==marker
 entries={e['id']:e for e in sm['entries']};entries0={e['id']:e for e in sm0['entries']};assert len(entries)==len(entries0)==815
 ids=p['private_source_ids'];assert len(ids)==len(set(ids))==168
 for sid in ids:
  d=entries[sid]['current_mathematical_destination'];d0=entries0[sid]['current_mathematical_destination'];assert d['formal_owner']==p['path']and d['formal_owner_sha256']==p['candidate_sha256'];name=d['lexical_private_identity'];hits=[e for n,e in a.items()if n.startswith('_private.')and n.endswith('.'+name)];assert len(hits)==1 and hits[0]['is_theorem'];d['formal_owner_sha256']=d0['formal_owner_sha256']
  if sid=='OPTLIB-0090':assert d['proof_refinement']=='admm-young-038';d['proof_refinement']=d0['proof_refinement']
 assert sm==sm0,'Only current owner SHA views and0090proof revision may change'
 for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']:
  text=(B/n).read_text();pr=old('experiment/optlib-merge/'+n).decode();assert text.startswith(pr)and 'admm-young-038'in text[len(pr):]
 records=read('experiment/optlib-merge/runtime/admm-young-038/compile-results.json')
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
  if original.name in ['BCDCanonicalRecovery.lean','Polish028Recovery.lean']:expected=expected.replace('runtime/bcd-027/old-type-recoveries.json','runtime/admm-young-038/inherited-027-recoveries.json').replace('runtime/polish-028/old-type-recoveries.json','runtime/admm-young-038/inherited-028-recoveries.json')
  assert source.read_text()==expected
 assert effects['owner_constants_before']==effects['owner_constants_after']==len(a)and effects['full_types_retained']==len(a)and effects['non_theorem_bodies_retained']==sum(e['value_expr']is not None for e in a.values())
 assert effects['new_public_theorems']==effects['new_definitions']==effects['new_private_helpers']==effects['new_compiler_helpers']==0
 for key,suffix in [('canonical','canonical-api-review'),('source','source-contract-review')]:
  q=read('experiment/optlib-merge/docs/batches/admm-young-038-'+suffix+'.json');assert q['verdict']=='approved'and not q['blocking_findings']and q['base_commit']==base
  assert all(checked(e)for e in q['reviewed_files'])
  assert ref(file)in q['reviewed_files']and ref(D/'admm-young-038-plan.json')in q['reviewed_files']
 out=dict(result='passed',revision_id='admm-young-038',base_commit=base,plan=ref(D/'admm-young-038-plan.json'),original_sources=815,original_conclusions=695,original_auxiliary_data=120,original_units=439,admm_private_source_obligations_preserved=168,no_core_content_reduction=True,owner_constants_before=len(b),owner_constants_after=len(a),full_types_retained=len(a),non_theorem_bodies_retained=sum(e['value_expr']is not None for e in a.values()),new_public_theorems=0,new_definitions=0,new_private_helpers=0,new_compiler_helpers=0,formal_modules=377,unchanged_formal_modules_byte_exact=376,core_checks=sum(e['kind']=='core'for e in records),consumer_checks=sum(e['kind']=='consumer'for e in records),compile=ref(RT/'compile-results.json'),before_exports=ref(RT/'before-exports.json'),after_exports=ref(RT/'after-exports.json'),effects=ref(D/'admm-young-038-effects.json'),baseline=ref(RT/'baseline-receipt.json'),history=ref(hist),reviews=[ref(D/'batches'/('admm-young-038-'+k+'.json'))for k in ['source-contract-review','canonical-api-review']],readme_unchanged=True,local_only=True,pushed=False)
 if not candidate:
  cp=read('experiment/optlib-merge/docs/admm-young-038-checkpoint.json');assert cp['status']=='accepted'and cp['validation']==ref(D/'admm-young-038-validation.json')and cp['validator']==ref(Path(__file__).resolve())
 return out
if __name__=='__main__':
 result=validate('--candidate'in sys.argv);(D/'admm-young-038-validation.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');print('PASS ADMM038:',result['full_types_retained'],'complete types,168private sources,',result['core_checks'],'core/',result['consumer_checks'],'consumers; no new declarations or core reduction')
