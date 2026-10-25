from pathlib import Path
import json,re,hashlib,subprocess,time
r=Path(__file__).resolve().parents[3];p=r/'.lake/packages/mathlib';rt=r/'experiment/optlib-merge/runtime/architecture';sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();records=[x for x in json.loads((rt/'dependency-results.json').read_text()) if x['exit_code']==0] if (rt/'dependency-results.json').exists() else [];attempts=[];seen=set()
assert subprocess.check_output(['git','branch','--show-current'],cwd=r,text=True).strip()=='optlib-merge'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=p,text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
assert not subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=p,text=True)
def visit(source):
 dest=p/'.lake/build/lib/lean'/source.relative_to(p).with_suffix('.olean')
 if dest.exists():return
 if source in seen:return
 seen.add(source)
 for mod in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)',source.read_text(),re.M):
  child=p/(mod.replace('.','/')+'.lean')
  if child.exists():visit(child)
 for attempt in range(20):
  log=rt/('dependency_'+str(source.relative_to(p)).replace('/','_')+'_attempt'+str(len(attempts)+1)+'.log');dest.parent.mkdir(parents=True,exist_ok=True);cmd=['lake','env','lean','-DrelaxedAutoImplicit=false','--root=.lake/packages/mathlib','-o',str(dest.relative_to(r)),str(source.relative_to(r))];start=time.monotonic()
  with log.open('w') as f:code=subprocess.call(cmd,cwd=r,stdout=f,stderr=subprocess.STDOUT)
  record={'path':str(source.relative_to(r)),'sha256':sha(source),'command':cmd,'exit_code':code,'seconds':round(time.monotonic()-start,3),'log':str(log.relative_to(r)),'log_sha256':sha(log)};attempts.append(record);(rt/'dependency-attempts.json').write_text(json.dumps(attempts,ensure_ascii=False,indent=2)+'\n');print(source.relative_to(p),code,flush=True)
  if code==0:
   records.append(record);(rt/'dependency-results.json').write_text(json.dumps(records,ensure_ascii=False,indent=2)+'\n');return
  missing=re.search(r"of module ([\w.]+) does not exist",log.read_text())
  if missing:
   child=p/(missing[1].replace('.','/')+'.lean');assert child.exists() and child not in seen,(missing[1],str(source));visit(child);continue
  print(log.read_text(),flush=True);raise SystemExit(code)
 raise RuntimeError('Too many dependency attempts')
for source in sorted((p/'Mathlib').rglob('*.lean')):visit(source)
visit(p/'Mathlib.lean');print('PASS fixed mathlib dependencies',len(records),flush=True)
