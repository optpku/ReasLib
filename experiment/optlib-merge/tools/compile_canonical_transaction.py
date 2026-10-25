#!/usr/bin/env python3
"""Serial public-content transaction verification (generalized new certificate list).

Every later content batch must register a transaction; this compiler does not
promote acceptance. Old evidence is read only and the new runtime is separate.
"""
from pathlib import Path
from canonical_api_rewrite import rewrite as canonical_rewrite
import argparse,json,subprocess,hashlib
ROOT=Path(__file__).resolve().parents[3]
BASE=ROOT/'experiment/optlib-merge'
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('mode',choices=['core','consumers'])
p.add_argument('--plan',required=True)
p.add_argument('--prior',required=True)
p.add_argument('--runtime',required=True)
a=p.parse_args()
assert a.runtime.replace('-','').isalnum()
RUNTIME=BASE/'runtime'/a.runtime
PLAN_PATH=ROOT/a.plan;PRIOR_PATH=ROOT/a.prior
PLAN=json.loads(PLAN_PATH.read_text());PRIOR=json.loads(PRIOR_PATH.read_text())
assert subprocess.check_output(['git','branch','--show-current'],cwd=ROOT,text=True).strip()=='optlib-merge'
sha_file=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert PLAN['prior_validation']=={'path':a.prior,'sha256':sha_file(PRIOR_PATH)}, 'Wrong transaction baseline'
registry=json.loads((BASE/'docs/owner-revisions.json').read_text())
parent=registry['revisions'][-1]
canonical=lambda x:hashlib.sha256(json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()).hexdigest()
assert PLAN['parent_revision']=={'revision_id':parent['revision_id'],'sha256':canonical(parent)}
assert parent['validation']==PLAN['prior_validation']
for revision in registry['revisions']:
 v=json.loads((ROOT/revision['validation']['path']).read_text())
 references=v['checked_records']+v['expression_export_artifacts']+[v['consumer_context']]+v['immutable_historical_artifacts']
 assert not any(x.get('path','').startswith(str(RUNTIME.relative_to(ROOT))+'/') or x.get('log','').startswith(str(RUNTIME.relative_to(ROOT))+'/') for x in references), 'Runtime already holds accepted immutable evidence'
RUNTIME.mkdir(exist_ok=True)
# Same unique Lean serialization lock as source-only transactions.
import fcntl
_verifier_lock=(BASE/'runtime/indicator/verifier.lock').open('r+')
fcntl.flock(_verifier_lock,fcntl.LOCK_EX|fcntl.LOCK_NB)

assert 'version 4.30.0' in subprocess.check_output(['lake','env','lean','--version'],cwd=ROOT,text=True)
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'

# Core cache binds all nonlocal elaboration inputs. ReasLib transitive source
# hashes are additionally bound per record below, so adding a source need not
# invalidate unrelated modules. No unbound partial record is reusable.
context_paths=[Path(__file__).resolve(),ROOT/'experiment/optlib-merge/tools/canonical_api_rewrite.py',PLAN_PATH,PRIOR_PATH,ROOT/'lean-toolchain',ROOT/'lake-manifest.json']+sorted((ROOT/'.lake/packages').rglob('*.lean'))
core_context={'inputs':{str(p.relative_to(ROOT)):sha_file(p) for p in context_paths}}
core_context_sha=hashlib.sha256(json.dumps(core_context,sort_keys=True).encode()).hexdigest()
# Reused accepted core evidence requires exactly unchanged external sources.
prior_context=json.loads((ROOT/PRIOR['consumer_context']['path']).read_text())['inputs']
assert {p:h for p,h in core_context['inputs'].items() if p.startswith('.lake/packages/')}=={p:h for p,h in prior_context.items() if p.startswith('.lake/packages/')}
if a.mode=='core':
 (RUNTIME/'core-context.json').write_text(json.dumps({'sha256':core_context_sha,**core_context},ensure_ascii=False,indent=2)+'\n')
 from pathlib import Path
 import re,json,hashlib,subprocess,time
 r=ROOT;b=BASE;rt=RUNTIME;rt.mkdir(exist_ok=True);(rt/'compile').mkdir(exist_ok=True)
 assert subprocess.check_output(['git','branch','--show-current'],cwd=r,text=True).strip()=='optlib-merge'
 assert '4.30.0' in subprocess.check_output(['lake','env','lean','--version'],cwd=r,text=True)
 prior=PRIOR;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 assert sha(r/'lake-manifest.json')==prior['manifest_sha256']
 for pkg in json.loads((r/'lake-manifest.json').read_text())['packages']:assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=r/'.lake/packages'/pkg['name'],text=True).strip()==pkg['rev']
 old={x['path']:x for x in prior['core']};modules={str(p.relative_to(r).with_suffix('')).replace('/','.'):p for p in (r/'ReasLib').rglob('*.lean')};imp=re.compile(r'^\s*(?:public\s+)?import\s+([\w.]+)',re.M);ordered=[];seen=set();visiting=set()
 def visit(m):
  if m in seen:return
  assert m not in visiting,m
  visiting.add(m)
  for dep in imp.findall(modules[m].read_text()):
   if dep in modules:visit(dep)
  visiting.remove(m);seen.add(m);ordered.append(m)
 for m in modules:visit(m)
 affected=set();records=[]
 partial=rt/'core-partial.json';cached={x['path']:x for x in json.loads(partial.read_text())} if partial.exists() else {}
 old_fingerprints={};new_fingerprints={}
 def fingerprint(m, previous=False):
  memo=old_fingerprints if previous else new_fingerprints
  if m in memo:return memo[m]
  p=modules.get(m,r/'ReasLib.lean');relative=str(p.relative_to(r));record=cached.get(relative,old.get(relative))
  own=record['sha256'] if previous and record else sha(p)
  deps=[x for x in imp.findall(p.read_text()) if x in modules]
  memo[m]=hashlib.sha256((own+''.join(fingerprint(x,previous) for x in deps)).encode()).hexdigest()
  return memo[m]
 for m in ordered+['ReasLib']:
  p=modules.get(m,r/'ReasLib.lean');relative=str(p.relative_to(r));deps=imp.findall(p.read_text());changed=relative not in old or sha(p)!=old[relative]['sha256'] or any(x in affected for x in deps)
  if changed:affected.add(m)
  if not changed:
   x=old[relative];assert x['exit_code']==0;records.append({**x,'architecture_evidence':'retained_exact_source_and_unaffected_import_closure'});continue
  if relative in cached and cached[relative].get('core_context_sha256')==core_context_sha and fingerprint(m,True)==fingerprint(m) and cached[relative]['sha256']==sha(p) and (r/cached[relative]['log']).exists() and sha(r/cached[relative]['log'])==cached[relative]['log_sha256']:
   records.append({**cached[relative],'import_closure_sha256':fingerprint(m),'core_context_sha256':core_context_sha});continue
  dest=r/'.lake/build/lib/lean'/Path(relative).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
  log=rt/'compile'/(relative.replace('/','_')+'.log');cmd=['lake','env','lean','-DrelaxedAutoImplicit=false','-o',str(dest.relative_to(r)),relative];start=time.monotonic()
  with log.open('w') as f:code=subprocess.call(cmd,cwd=r,stdout=f,stderr=subprocess.STDOUT)
  x={'path':relative,'sha256':sha(p),'command':cmd,'exit_code':code,'seconds':round(time.monotonic()-start,3),'log':str(log.relative_to(r)),'log_sha256':sha(log),'architecture_evidence':'fresh_serial_compile','import_closure_sha256':fingerprint(m),'core_context_sha256':core_context_sha}
  print(relative,code,flush=True)
  if code:print(log.read_text(),flush=True);raise SystemExit(code)
  records.append(x);partial.write_text(json.dumps(records,ensure_ascii=False,indent=2)+'\n')
 assert all(sha(modules.get(m,r/'ReasLib.lean'))==x['sha256'] for m,x in zip(ordered+['ReasLib'],records)), 'Core source changed during compilation'
 assert all(sha_file(ROOT/p)==h for p,h in core_context['inputs'].items()), 'Core compiler context changed'
 (rt/'core-results.json').write_text(json.dumps(records,ensure_ascii=False,indent=2)+'\n');print('PASS CORE',len(records),'fresh',sum(x['architecture_evidence']=='fresh_serial_compile' for x in records),flush=True)
else:
 from pathlib import Path
 import json,re,hashlib,subprocess,time
 r=ROOT;b=BASE;rt=RUNTIME;prior=PRIOR;plan=PLAN;relocation=json.loads((b/'relocation.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();(rt/'compile').mkdir(exist_ok=True);(rt/'certificates').mkdir(exist_ok=True)
 assert subprocess.check_output(['git','branch','--show-current'],cwd=r,text=True).strip()=='optlib-merge'
 imp=re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)',re.M)
 def rewrite(s):
  s=canonical_rewrite(s)
  s=s.replace('ReasLib.Optimization.Proximal.Scalar.Interval','ReasLib.Optimization.Proximal.Indicator')
  if 'prox_extendedIndicator_eq_projection_mapping' in s and 'import ReasLib.Optimization.Proximal.Indicator' not in s:
   s='import ReasLib.Optimization.Proximal.Indicator\n'+s
  # Historical runtime audits contain literal IO output paths. Retain their
  # complete Lean statements/proofs, while isolating generated JSON in this
  # transaction so a module-owner refactor cannot overwrite accepted evidence.
  program_sha = hashlib.sha256(s.encode()).hexdigest()
  def redirect_output(match):
   original = match.group(1)
   destination = rt/'certificate-artifacts'/program_sha[:20]/Path(original).name
   destination.parent.mkdir(parents=True,exist_ok=True)
   return 'IO.FS.writeFile "'+str(destination.relative_to(r))+'"'
  return re.sub(r'IO\.FS\.writeFile\s+"([^"\n]+)"',redirect_output,s)
 def resolve(s):
  p=r/s
  if p.exists():return p
  for x in relocation['files']:
   if x['old_path']==s:return r/x['new_path']
  x=relocation['ignored_runtime_prefix']
  assert s.startswith(x['old_path']+'/'),s
  return r/x['new_path']/s[len(x['old_path'])+1:]
 # Freeze every input that can change elaboration or acceptance scope. No unbound
 # historical partial record is reusable under this checker.
 assert json.loads((rt/'core-context.json').read_text())=={'sha256':core_context_sha,**core_context}, 'Core verification context differs'
 context_paths=[rt/'core-context.json',PRIOR_PATH,r/'lean-toolchain',r/'lake-manifest.json',PLAN_PATH,rt/'core-results.json',Path(__file__).resolve()]
 context_paths+=sorted((r/'ReasLib').rglob('*.lean'))+[r/'ReasLib.lean']+sorted((r/'Books').rglob('*.lean'))+sorted((b/'tests').rglob('*.lean'))
 context_paths+=sorted((r/'.lake/packages').rglob('*.lean'))+[r/plan['full_audit_source']]
 run_context={'inputs':{str(p.relative_to(r)):sha(p) for p in context_paths},'dependency_source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=r/'.lake/packages/mathlib',text=True).strip()}
 run_context_sha256=hashlib.sha256(json.dumps(run_context,sort_keys=True).encode()).hexdigest()
 (rt/'consumer-run-context.json').write_text(json.dumps({'sha256':run_context_sha256,**run_context},ensure_ascii=False,indent=2)+'\n')
 partial=rt/'consumer-partial.json';cache={x['path']:x for x in json.loads(partial.read_text())} if partial.exists() else {};records=[]
 def check(p,kind,original=None):
  relative=str(p.relative_to(r))
  # Books supports both historical module roots. Compile each name that exists
  # in the import graph: the kernel module name cannot be repaired by copying an olean.
  variants=[(relative, None)]
  if relative.startswith('Books/'):
   variants.append((relative[len('Books/'):], 'Books'))
  cached=cache.get(relative)
  outputs=[r/'.lake/build/lib/lean'/Path(q).with_suffix('.olean') for q,root in variants]
  if cached and cached['kind']==kind and cached.get('run_context_sha256')==run_context_sha256 and cached['sha256']==sha(p) and sha(r/cached['log'])==cached['log_sha256'] and all(x.exists() for x in outputs) and cached.get('module_roots')==[v[1] for v in variants]:
   records.append(cached);return
  log=rt/'compile'/(relative.replace('/','_')+'.log');commands=[];start=time.monotonic();code=0
  with log.open('w') as f:
   for (q,root),dest in zip(variants,outputs):
    dest.parent.mkdir(parents=True,exist_ok=True)
    cmd=['lake','env','lean','-DrelaxedAutoImplicit=false']
    if root:cmd+=['--root='+root]
    cmd+=['-o',str(dest.relative_to(r)),relative];commands.append(cmd)
    code=subprocess.call(cmd,cwd=r,stdout=f,stderr=subprocess.STDOUT)
    if code:break
  record={'run_context_sha256':run_context_sha256,'path':relative,'kind':kind,'sha256':sha(p),'commands':commands,'module_roots':[v[1] for v in variants],'exit_code':code,'seconds':round(time.monotonic()-start,3),'log':str(log.relative_to(r)),'log_sha256':sha(log),'prior_certificate':original}
  print(kind,relative,code,flush=True)
  if code:print(log.read_text(),flush=True);raise SystemExit(code)
  if kind=='source_certificate':
   axioms=[]
   for part in re.findall(r'depends on axioms: \[([^\]]*)\]',log.read_text()):axioms+=re.findall(r'[A-Za-z_][A-Za-z_.]*',re.sub(r'\.\{[^}]*\}','',part))
   assert set(axioms)<={'propext','Classical.choice','Quot.sound'},(relative,set(axioms))
  records.append(record);partial.write_text(json.dumps(records,ensure_ascii=False,indent=2)+'\n')
 # Recheck every previously certified recovery/smoke/fulltype/axiom body, not just imports.
 for i,x in enumerate(prior['certificate_checks']):
  old=resolve(x['path'])
  if 'runtime' in old.parts:
   assert sha(old)==x['sha256'],old
   p=rt/'certificates'/f'{i:03d}_{old.name}';p.write_text(rewrite(old.read_text()))
  else:
   p=old
   base=subprocess.check_output(['git','show',plan['base_commit']+':'+str(p.relative_to(r))],cwd=r)
   assert hashlib.sha256(base).hexdigest()==x['sha256'],p
   assert p.read_text()==canonical_rewrite(base.decode()), 'Unplanned source recovery change: '+str(p)
  check(p,'source_certificate',x['path'])
 # Every prior smoke is a separate consumer obligation, including source-only batches.
 for i,x in enumerate(prior['architecture_smokes']):
  old=resolve(x['path'])
  baseline=subprocess.check_output(['git','show',plan['base_commit']+':'+str(old.relative_to(r))],cwd=r) if 'runtime' not in old.parts else old.read_bytes()
  assert hashlib.sha256(baseline).hexdigest()==x['sha256'],old
  assert old.read_text()==(canonical_rewrite(baseline.decode()) if 'runtime' not in old.parts else baseline.decode()) or (str(old.relative_to(r)) in plan['consumer_proof_edits'] and sha(old)==next(z['candidate_sha256']for z in plan['file_changes']if z['path']==str(old.relative_to(r)))),old
  if 'runtime' in old.parts:
   p=rt/'certificates'/f'smoke_{i:03d}_{old.name}';p.write_text(rewrite(old.read_text()))
  else:p=old
  check(p,'architecture_smoke',x['path'])
 # New source proofs are explicitly ordered by the frozen plan, after every old certificate/smoke.
 nodes=plan['new_consumer_nodes'];paths=[x['path'] for x in nodes]
 assert len(paths)==len(set(paths)) and plan['full_audit_source'] not in paths
 assert all(x['kind'] in ('source_certificate','architecture_smoke') for x in nodes)
 assert not set(paths)&{x['path'] for x in prior['certificate_checks']+prior['architecture_smokes']}
 from proof_imports import imports
 positions={path[:-5].replace('/','.'):i for i,path in enumerate(paths)}
 for i,spec in enumerate(nodes):
  for mod in imports((r/spec['path']).read_text()):
   assert mod not in positions or positions[mod]<i,'New consumer dependencies are not ordered'
 for spec in nodes:
  p=r/spec['path']
  assert sha(p)==spec['sha256']
  check(p,spec['kind'])
 check(r/plan['full_audit_source'],'source_certificate')
 # Every affected Book and its complete Book import prerequisites, plus selected historical consumers.
 core=json.loads((rt/'core-results.json').read_text());changed={x['path'][:-5].replace('/','.') for x in core if x['architecture_evidence']=='fresh_serial_compile'}
 books=list((r/'Books').rglob('*.lean'));aliases={}
 for p in books:
  aliases[str(p.relative_to(r).with_suffix('')).replace('/','.')]=p
  aliases[str(p.relative_to(r/'Books').with_suffix('')).replace('/','.')]=p
 affected={p for p in books if set(imp.findall(p.read_text()))&changed}
 # Scope: all direct affected consumers plus their full prerequisite closure;
 # unrelated transitive chapter/book aggregators remain outside this migration transaction.
 for x in prior['book_consumers']:affected.add(resolve(x['path']))
 ordered=[];seen=set();visiting=set()
 def visit(p):
  if p in seen:return
  assert p not in visiting,p
  visiting.add(p)
  for dep in imp.findall(p.read_text()):
   if dep in aliases:visit(aliases[dep])
  visiting.remove(p);seen.add(p);ordered.append(p)
 for p in sorted(affected):visit(p)
 for p in ordered:check(p,'book_consumer' if p in affected else 'book_import_prerequisite')
 x=prior['legacy_orbit_contract'];p=resolve(x['path']);
 if 'runtime' in p.parts:
  q=rt/'certificates'/'legacy-orbit.lean';q.write_text(rewrite(p.read_text()));p=q
 check(p,'legacy_orbit_contract',x['path'])
 # Entering context is not evidence of executing a consumer. Demand actual coverage.
 for old in prior['certificate_checks']:
  assert any(x.get('prior_certificate')==old['path'] and x['kind']=='source_certificate' for x in records),old['path']
 for old in prior['architecture_smokes']:
  assert any(x.get('prior_certificate')==old['path'] and x['kind']=='architecture_smoke' for x in records),old['path']
 for old in prior['book_consumers']+prior['book_import_closure']:
  assert any(x['path']==str(resolve(old['path']).relative_to(r)) and x['kind'] in ('book_consumer','book_import_prerequisite') for x in records),old['path']
 assert any(x.get('prior_certificate')==prior['legacy_orbit_contract']['path'] and x['kind']=='legacy_orbit_contract' for x in records)
 assert set(paths)|{plan['full_audit_source']} <= {x['path'] for x in records}
 assert all(sha(r/p)==h for p,h in run_context['inputs'].items()),'Consumer run context changed during compilation'
 (rt/'consumer-results.json').write_text(json.dumps(records,ensure_ascii=False,indent=2)+'\n');print('PASS CONSUMERS',len(records),'certificates',len(prior['certificate_checks']),'affected_books',len(affected),'book_closure',len(ordered),flush=True)
