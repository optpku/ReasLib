"""Replay immutable historical guards for EReal stationarity refinement030 on exact Git worktrees with isolated indexes.

These are historical subjects. Current BCD acceptance is checked separately.
No branch, real index, accepted evidence or current mathematical module is changed.
"""
from pathlib import Path
import subprocess,sys,json,hashlib,tempfile,os,shutil
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';RT=B/'runtime/ereal-cluster-032';sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
from git_reader import BlobSession,_ACTIVE,read_git_bytes
subjects=[('expanded-and-refinement','5a67390bca52378b12c5dfa1d2dec9629b5c24e9','render_merge_reports.py'),('copyright','5362d65cef14667933e79cb140227a4f8ac008fa','validate_copyright_headers'),('bcd','541408cd4718e4dad5b9a73267686976d85b1f3e','validate_bcd_refinement'),('polish','be2cacc005218fde46106ec048297a6bc06b1765','validate_polish028'),('variable-bcd','60be0b5dcf21c4b3fddf246e34dbd9101feb53b4','validate_bcd_variable'),('ereal-stationarity','229542ab2a9b448d703fbf9d23d58ec1c6755f8a','validate_ereal_stationarity'),('ereal-transport','f2b300c3ee50b0f8bf596dfffad8bd44d155c2c1','validate_ereal_transport')]
receipts=[]
for tag,commit,tool in subjects:
 with tempfile.TemporaryDirectory(prefix='ReasLib-bcd-history-')as tmp:
  S=Path(tmp);session=BlobSession(R);token=_ACTIVE.set(session);paths=subprocess.check_output(['git','ls-tree','-r','--name-only',commit],cwd=R,text=True).splitlines();inventory={}
  try:
   for path in paths:
    data=read_git_bytes(R,commit,path);f=S/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(data);inventory[path]=hashlib.sha256(data).hexdigest()
  finally:_ACTIVE.reset(token);session.close()
  (S/'.git').symlink_to(R/'.git',target_is_directory=True);(S/'.lake').mkdir();(S/'.lake/packages').symlink_to(R/'.lake/packages',target_is_directory=True)
  sr=S/'experiment/optlib-merge/runtime';sr.mkdir();isolated=['expanded-owner-audits','refinement-owner-audits']
  for f in (B/'runtime').iterdir():
   if f.name not in isolated:(sr/f.name).symlink_to(f,target_is_directory=f.is_dir());continue
   (sr/f.name).mkdir()
   for rev in f.iterdir():
    if rev.name!='architecture-022':(sr/f.name/rev.name).symlink_to(rev,target_is_directory=rev.is_dir());continue
    dest=sr/f.name/rev.name;dest.mkdir()
    for child in rev.iterdir():(dest/child.name).symlink_to(child,target_is_directory=child.is_dir())
  before={kind:set((sr/kind/'architecture-022').iterdir())for kind in isolated};env=os.environ.copy();env.update(GIT_INDEX_FILE=str(S/'isolated-index'),GIT_WORK_TREE=str(S),PYTHONDONTWRITEBYTECODE='1');subprocess.run(['git','read-tree',commit],cwd=S,env=env,check=True)
  if tool.endswith('.py'):cmd=[sys.executable,'-B','experiment/optlib-merge/tools/'+tool]
  else:cmd=[sys.executable,'-B','-c','import sys,json;sys.path.insert(0,"experiment/optlib-merge/tools");from '+tool+' import validate;print(json.dumps(validate(),ensure_ascii=False))']
  log=RT/(tag+'-historical.log')
  with log.open('w')as out:code=subprocess.call(cmd,cwd=S,env=env,stdout=out,stderr=subprocess.STDOUT)
  assert code==0,log.read_text()[-6000:]
  changed={p for p,h in inventory.items()if sha(S/p)!=h};allowed={'experiment/optlib-merge/'+p for p in ['MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md','docs/merge-statistics.json']}
  assert changed<=allowed,changed
  copied=[]
  for kind,prior in before.items():
   for f in set((sr/kind/'architecture-022').iterdir())-prior:
    dest=RT/'historical-audits'/tag/kind/f.name;dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists();shutil.copytree(f,dest);copied.append(dict(path=str((dest/'audit.json').relative_to(R)),sha256=sha(dest/'audit.json')))
  inv=RT/(tag+'-snapshot.json');inv.write_text(json.dumps(dict(commit=commit,files=inventory),indent=2)+'\n');receipts.append(dict(subject=tag,commit=commit,result='passed',command=cmd,log=dict(path=str(log.relative_to(R)),sha256=sha(log)),snapshot=dict(path=str(inv.relative_to(R)),sha256=sha(inv)),isolated_git_index=True,audits=copied));print('PASS exact historical',tag,flush=True)
(RT/'historical-validation.json').write_text(json.dumps(receipts,indent=2)+'\n')
