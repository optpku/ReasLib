"""Single-executor full affected import closure for append-only KL tail/BCD044."""
from pathlib import Path
import fcntl,hashlib,json,re,subprocess,sys
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/subdiff-calculus-045'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
put=lambda p,x:p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
p=json.loads((D/'subdiff-calculus-045-plan.json').read_text());base=p['base_commit'];owners=[f['owner']for f in p['files']]
assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()==base
RT.mkdir(parents=True,exist_ok=True)
def run(source,tag,out=None,original=None):
 log=RT/(tag+'.log');assert not log.exists(),log
 cmd=['lake','env','lean']+(['-o',str(out)]if out else [])+[str(source.relative_to(R))]
 with log.open('w')as f:rc=subprocess.call(cmd,cwd=R,stdout=f,stderr=subprocess.STDOUT)
 e=dict(path=str((original or source).relative_to(R)),sha256=sha(original or source),compiled_source=ref(source),command=cmd,exit_code=rc,log=str(log.relative_to(R)),log_sha256=sha(log))
 print(tag,rc,flush=True)
 if rc:raise RuntimeError(str(log))
 return e
def exporter(tag):
 trusted=R/p['trusted_exporter']['path'];assert sha(trusted)==p['trusted_exporter']['sha256'];src=trusted.read_text();k=src.index('import Lean');src='module\n'+''.join('import all '+o+'\n'for o in owners)+src[k:]
 k=src.index('    if !(#[');j=src.index(' : Array String)',k);src=src[:k]+'    if !(#['+','.join(json.dumps(o)for o in owners)+']'+src[j:]
 src=re.sub(r'IO.FS.writeFile "[^"]+"','IO.FS.writeFile "'+str((RT/(tag+'-exports.json')).relative_to(R))+'"',src)
 f=RT/(tag+'-exports.lean');assert not f.exists();f.write_text(src);e=run(f,tag+'-exports');e['owner_sources']=[ref(R/x['path'])for x in p['files']];e['base_commit']=base;put(RT/(tag+'-export-check.json'),e)
with(B/'runtime/indicator/verifier.lock').open('a')as lock:
 fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 if '--baseline'in sys.argv:
  records=[]
  for i,f in enumerate(p['files']):
   src=R/f['path'];assert sha(src)==f['before_sha256'];records.append(run(src,'baseline-owner-'+str(i),R/'.lake/build/lib/lean'/Path(f['path']).with_suffix('.olean')))
  put(RT/'baseline-compile.json',records);exporter('before')
 else:
  for f in p['files']:assert sha(R/f['path'])==f['candidate_sha256']
  imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M)
  formal=['ReasLib.lean']+[str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')]
  tests=[str(f.relative_to(R))for d in ['Books','experiment/optlib-merge/tests']for f in(R/d).rglob('*.lean')]
  mods={f[:-5].replace('/','.'):f for f in formal+tests};norm=lambda n:n.replace('«','').replace('»','')
  deps={m:{norm(n)for n in imp.findall((R/f).read_text())}&set(mods)for m,f in mods.items()};aff=set(owners)
  while True:
   ns=aff|{m for m in mods if deps[m]&aff}
   if ns==aff:break
   aff=ns
  seen=set();order=[]
  def visit(m):
   if m in seen:return
   seen.add(m)
   for n in sorted(deps[m]&aff):visit(n)
   order.append(m)
  for m in sorted(aff):visit(m)
  put(RT/'affected-modules.json',[mods[m]for m in order]);print('affected',len(order),flush=True)
  records=[]
  if '--resume'in sys.argv:
   for e in json.loads((RT/'compile-results.json').read_text()):
    assert e['exit_code']==0 and sha(R/e['path'])==e['sha256']and sha(R/e['log'])==e['log_sha256']and sha(R/e['compiled_source']['path'])==e['compiled_source']['sha256']
    assert e['path']==mods[order[len(records)]];records.append(e)
  for m in order[len(records):]:
   f=R/mods[m];source=f
   if f.name in ['BCDCanonicalRecovery.lean','Polish028Recovery.lean']:
    source=RT/f.name;source.write_text(f.read_text().replace('runtime/bcd-027/old-type-recoveries.json','runtime/subdiff-calculus-045/inherited-027-recoveries.json').replace('runtime/polish-028/old-type-recoveries.json','runtime/subdiff-calculus-045/inherited-028-recoveries.json'))
   out=R/'.lake/build/lib/lean'/Path(mods[m]).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
   e=run(source,'compile-'+mods[m].replace('/','_'),out,f);e['kind']='core'if mods[m]in formal else 'consumer';records.append(e);put(RT/'compile-results.json',records)
  exporter('after')
print('CALCULUS045 serial checks complete',flush=True)
