"""Serial, proof-body-only EReal PG rates040 evidence."""
from pathlib import Path
import fcntl,hashlib,json,re,subprocess,sys
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/pg-explicit-041'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
put=lambda p,x:p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
rel=lambda p:str(p.relative_to(R))
ref=lambda p:dict(path=rel(p),sha256=sha(p))
p=json.loads((D/'pg-explicit-041-plan.json').read_text());base=p['base_commit'];owner=p['owner'];path=owner.replace('.','/')+'.lean'
assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()==base
RT.mkdir(parents=True,exist_ok=True)
def run(source,tag,out=None,original=None):
 log=RT/(tag+'.log');assert not log.exists(),log
 cmd=['lake','env','lean']+(['-o',str(out)]if out else [])+[rel(source)]
 with log.open('w')as f:rc=subprocess.call(cmd,cwd=R,stdout=f,stderr=subprocess.STDOUT)
 e=dict(path=rel(original or source),sha256=sha(original or source),compiled_source=ref(source),command=cmd,exit_code=rc,log=rel(log),log_sha256=sha(log))
 print(tag,rc,flush=True)
 if rc:raise RuntimeError(str(log))
 return e
def exporter(tag):
 src=(R/p['trusted_exporter']['path']).read_text();k=src.index('import Lean');src='module\nimport all '+owner+'\n'+src[k:]
 src=src.replace('    if n.toString.startsWith "_private." then continue\n','')
 k=src.index('    if !(#[');j=src.index(' : Array String)',k);src=src[:k]+'    if !(#['+json.dumps(owner)+']'+src[j:]
 if '("level_params"'not in src:src=src.replace('("name",toJson n.toString),','("name",toJson n.toString),("level_params",toJson (ci.levelParams.map Name.toString)),')
 src=re.sub(r'IO.FS.writeFile "[^"]+"','IO.FS.writeFile "'+rel(RT/(tag+'-exports.json'))+'"',src)
 f=RT/(tag+'-exports.lean');assert not f.exists();f.write_text(src)
 e=run(f,tag+'-exports');e['owner_source']=ref(R/path);e['base_commit']=base;put(RT/(tag+'-export-check.json'),e)
with(B/'runtime/indicator/verifier.lock').open('a')as lock:
 fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 if '--baseline'in sys.argv:
  assert sha(R/path)==p['before_sha256']
  e=run(R/path,'baseline-owner',R/'.lake/build/lib/lean'/Path(path).with_suffix('.olean'));put(RT/'baseline-compile.json',e)
  exporter('before')
 else:
  assert sha(R/path)==p['candidate_sha256']
  imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M)
  formal=['ReasLib.lean']+[rel(f)for f in(R/'ReasLib').rglob('*.lean')]
  tests=[rel(f)for d in ['Books','experiment/optlib-merge/tests']for f in(R/d).rglob('*.lean')]
  mods={f[:-5].replace('/','.'):f for f in formal+tests};norm=lambda n:n.replace('«','').replace('»','')
  deps={m:{norm(n)for n in imp.findall((R/f).read_text())}&set(mods)for m,f in mods.items()};aff={owner}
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
    assert e['path']==mods[order[len(records)]]
    records.append(e)
   print('reusing',len(records),'exact-source successful core checks',flush=True)
  for m in order[len(records):]:
   f=R/mods[m];source=f
   if f.name in ['BCDCanonicalRecovery.lean','Polish028Recovery.lean']:
    source=RT/f.name;source.write_text(f.read_text().replace('runtime/bcd-027/old-type-recoveries.json','runtime/pg-explicit-041/inherited-027-recoveries.json').replace('runtime/polish-028/old-type-recoveries.json','runtime/pg-explicit-041/inherited-028-recoveries.json'))
   out=R/'.lake/build/lib/lean'/Path(mods[m]).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
   e=run(source,'compile-'+mods[m].replace('/','_'),out,f);e['kind']='core'if mods[m]in formal else 'consumer';records.append(e);put(RT/'compile-results.json',records)
  exporter('after')
  src='import experiment.«optlib-merge».tests.PGExplicitRateRecovery\nimport Lean\nopen Lean Elab Command Meta\nrun_cmd liftTermElabM do\n  let ci ← getConstInfo ``OptlibRecovery.PGExplicitRate.old_geometric_contract\n  let axioms ← collectAxioms ``OptlibRecovery.PGExplicitRate.old_geometric_contract\n  IO.FS.writeFile "experiment/optlib-merge/runtime/pg-explicit-041/recovery-exports.json"\n    (Json.mkObj [("name",toJson ci.name.toString),("type_expr",toJson (reprStr ci.type)),("level_params",toJson (ci.levelParams.map Name.toString)),("axioms",toJson (axioms.map Name.toString)),("is_theorem",toJson ci.isTheorem)]).pretty\n'
  f=RT/'recovery-exports.lean';assert not f.exists();f.write_text(src)
  e=run(f,'recovery-exports');e['recovery_source']=ref(R/p['recovery']['path']);e['base_commit']=base
  put(RT/'recovery-export-check.json',e)
print('PG041 serial checks complete',flush=True)
