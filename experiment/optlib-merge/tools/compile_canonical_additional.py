"""Compile changed canonical consumers outside the old affected-owner closure."""
from pathlib import Path
import json,re,subprocess,time,hashlib,fcntl
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';RT=B/'runtime/canonical-023';P=B/'docs/architecture-023-plan.json';p=json.loads(P.read_text());assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge';sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();records=json.loads((RT/'consumer-results.json').read_text());done={x['path']for x in records};imp=re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)',re.M);aliases={}
for f in (R/'Books').rglob('*.lean'):
 aliases[str(f.relative_to(R).with_suffix('')).replace('/','.')]=f;aliases[str(f.relative_to(R/'Books').with_suffix('')).replace('/','.')]=f
seen=set();order=[];visiting=set()
def visit(f):
 if f in seen:return
 assert f not in visiting;visiting.add(f)
 for m in imp.findall(f.read_text()):
  if m in aliases:visit(aliases[m])
 visiting.remove(f);seen.add(f);order.append(f)
for path in p['changed_files']:
 if path.startswith('Books/'):visit(R/path)
context_paths=[Path(__file__).resolve(),P,RT/'consumer-run-context.json',RT/'consumer-results.json']+sorted((R/'ReasLib').rglob('*.lean'))+[R/'ReasLib.lean']+sorted((R/'Books').rglob('*.lean'))+sorted((R/'.lake/packages').rglob('*.lean'))
context={'inputs':{str(f.relative_to(R)):sha(f)for f in context_paths}};context_sha=hashlib.sha256(json.dumps(context,sort_keys=True).encode()).hexdigest();(RT/'additional-context.json').write_text(json.dumps({'sha256':context_sha,**context},indent=2)+'\n')
lock=(B/'runtime/indicator/verifier.lock').open('r+');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB);out=[]
for f in order:
 path=str(f.relative_to(R))
 if path in done:continue
 log=RT/'compile'/('additional_'+path.replace('/','_')+'.log');commands=[];code=0;t=time.monotonic()
 with log.open('w')as dest:
  for prefix in [None,'Books']:
   output=R/'.lake/build/lib/lean'/Path(path[len('Books/'):]if prefix else path).with_suffix('.olean');output.parent.mkdir(parents=True,exist_ok=True);cmd=['lake','env','lean','-DrelaxedAutoImplicit=false']+(['--root=Books']if prefix else[])+['-o',str(output.relative_to(R)),path];commands.append(cmd);code=subprocess.call(cmd,cwd=R,stdout=dest,stderr=subprocess.STDOUT)
   if code:break
 assert code==0,log.read_text()[-4000:]
 out.append(dict(run_context_sha256=context_sha,path=path,sha256=sha(f),kind='additional_changed_book_or_prerequisite',commands=commands,exit_code=code,seconds=time.monotonic()-t,log=str(log.relative_to(R)),log_sha256=sha(log)));(RT/'additional-partial.json').write_text(json.dumps(out,indent=2)+'\n');print('ADDITIONAL',path,flush=True)
assert all(sha(R/path)==h for path,h in context['inputs'].items())
(RT/'additional-results.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS changed Books complete closure',len(out),'additional actual consumers')
