from pathlib import Path
import re,json,hashlib,subprocess,time
r=Path(__file__).resolve().parents[3];b=r/'experiment/optlib-merge';rt=b/'runtime/architecture';rt.mkdir(exist_ok=True);(rt/'compile').mkdir(exist_ok=True)
assert subprocess.check_output(['git','branch','--show-current'],cwd=r,text=True).strip()=='optlib-merge'
assert '4.30.0' in subprocess.check_output(['lake','env','lean','--version'],cwd=r,text=True)
prior=json.loads((b/'docs/batches/l1space-validation.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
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
 if relative in cached and fingerprint(m,True)==fingerprint(m) and cached[relative]['sha256']==sha(p) and (r/cached[relative]['log']).exists() and sha(r/cached[relative]['log'])==cached[relative]['log_sha256']:
  records.append({**cached[relative],'import_closure_sha256':fingerprint(m)});continue
 dest=r/'.lake/build/lib/lean'/Path(relative).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
 log=rt/'compile'/(relative.replace('/','_')+'.log');cmd=['lake','env','lean','-DrelaxedAutoImplicit=false','-o',str(dest.relative_to(r)),relative];start=time.monotonic()
 with log.open('w') as f:code=subprocess.call(cmd,cwd=r,stdout=f,stderr=subprocess.STDOUT)
 x={'path':relative,'sha256':sha(p),'command':cmd,'exit_code':code,'seconds':round(time.monotonic()-start,3),'log':str(log.relative_to(r)),'log_sha256':sha(log),'architecture_evidence':'fresh_serial_compile','import_closure_sha256':fingerprint(m)}
 print(relative,code,flush=True)
 if code:print(log.read_text(),flush=True);raise SystemExit(code)
 records.append(x);partial.write_text(json.dumps(records,ensure_ascii=False,indent=2)+'\n')
(rt/'core-results.json').write_text(json.dumps(records,ensure_ascii=False,indent=2)+'\n');print('PASS CORE',len(records),'fresh',sum(x['architecture_evidence']=='fresh_serial_compile' for x in records),flush=True)
