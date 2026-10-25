"""Serial affected-owner and consumer compilation for EReal KL finite length036."""
from pathlib import Path
import json,re,hashlib,subprocess,fcntl,sys
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/ereal-length-036'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
put=lambda p,x:p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
p=json.loads((D/'ereal-length-036-plan.json').read_text());base=p['base_commit']
old=set(subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines())
formal=['ReasLib.lean']+[str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')]
tests=[str(f.relative_to(R))for d in ['Books','experiment/optlib-merge/tests']for f in(R/d).rglob('*.lean')]
changed=[n for n in formal+tests if n not in old or subprocess.check_output(['git','show',base+':'+n],cwd=R)!= (R/n).read_bytes()]
p['files']=[dict(path=n,before_sha256=hashlib.sha256(subprocess.check_output(['git','show',base+':'+n],cwd=R)).hexdigest()if n in old else None,candidate_sha256=sha(R/n))for n in changed];put(D/'ereal-length-036-plan.json',p)
imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M)
norm=lambda n:n.replace('«','').replace('»','')
mods={n[:-5].replace('/','.'):n for n in formal+tests};deps={m:{norm(n)for n in imp.findall((R/f).read_text())}&set(mods)for m,f in mods.items()}
aff={n[:-5].replace('/','.')for n in changed}
while True:
 new=aff|{m for m in mods if deps[m]&aff}
 if new==aff:break
 aff=new
seen=set();order=[]
def visit(m):
 if m in seen:return
 seen.add(m)
 for n in sorted(deps[m]&aff):visit(n)
 order.append(m)
for m in sorted(aff):visit(m)
put(RT/'affected-modules.json',[mods[m]for m in order]);print('affected',len(order),'core',sum(mods[m]in formal for m in order),flush=True)
with (B/'runtime/indicator/verifier.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 records=[]
 if '--resume' in sys.argv:
  previous=json.loads((RT/'compile-results.json').read_text())
  put(RT/'failed-attempt-compile-results.json',previous)
  for e in previous:
   if e['exit_code']!=0: break
   assert sha(R/e['path'])==e['sha256'] and sha(R/e['log'])==e['log_sha256']
   assert sha(R/e['compiled_source']['path'])==e['compiled_source']['sha256']
   assert e['path']==mods[order[len(records)]]
   records.append(e)
  print('reusing',len(records),'unchanged successful serial checks',flush=True)
 for m in order[len(records):]:
  path=mods[m];file=R/path;source=file
  if file.name in ['BCDCanonicalRecovery.lean','Polish028Recovery.lean']:
   source=RT/file.name;source.write_text(file.read_text().replace('runtime/bcd-027/old-type-recoveries.json','runtime/ereal-length-036/inherited-027-recoveries.json').replace('runtime/polish-028/old-type-recoveries.json','runtime/ereal-length-036/inherited-028-recoveries.json'))
  out=R/'.lake/build/lib/lean'/Path(path).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
  log=RT/('compile-'+path.replace('/','_')+'.log');cmd=['lake','env','lean','-o',str(out),str(source.relative_to(R))]
  with log.open('w')as f:rc=subprocess.call(cmd,cwd=R,stdout=f,stderr=subprocess.STDOUT)
  records.append(dict(path=path,sha256=sha(file),command=cmd,exit_code=rc,log=str(log.relative_to(R)),log_sha256=sha(log),compiled_source=dict(path=str(source.relative_to(R)),sha256=sha(source)),kind='core'if path in formal else 'consumer'))
  put(RT/'compile-results.json',records)
  print(path,rc,flush=True)
  if rc:sys.exit(1)
 # Complete current owner exports and axiom closure, not just selected examples.
 owners=['ReasLib.Analysis.KurdykaLojasiewicz.Basic', 'ReasLib.Analysis.KurdykaLojasiewicz.Uniform', 'ReasLib.Analysis.KurdykaLojasiewicz.Convergence', 'ReasLib.Optimization.Algorithms.ProximalGradient.ExtendedReal', 'ReasLib.Optimization.Algorithms.ProximalGradient.Convergence']
 src=(RT/'before-exports.lean').read_text();a=src.index('import Lean');src='module\n'+''.join('import all '+m+'\n'for m in owners)+src[a:]
 a=src.index('    if !(#[');b=src.index(' : Array String)',a);src=src[:a]+'    if !(#['+','.join(json.dumps(m)for m in owners)+']'+src[b:]
 src=re.sub(r'IO.FS.writeFile "[^"]+"','IO.FS.writeFile "experiment/optlib-merge/runtime/ereal-length-036/after-exports.json"',src)
 f=RT/'after-exports.lean';f.write_text(src);log=RT/'after-exports.log';cmd=['lake','env','lean',str(f.relative_to(R))]
 with log.open('w')as o:rc=subprocess.call(cmd,cwd=R,stdout=o,stderr=subprocess.STDOUT)
 put(RT/'export-check.json',dict(path=str(f.relative_to(R)),sha256=sha(f),command=cmd,exit_code=rc,log=str(log.relative_to(R)),log_sha256=sha(log)))
 assert rc==0,log
print('serial compilation and exports complete',flush=True)
