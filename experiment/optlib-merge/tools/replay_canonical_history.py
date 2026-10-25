"""Replay unchanged historical owner guards on an exact Git snapshot.

The snapshot is a historical subject, never a replacement for current API checks.
No live source, branch, index, cache, or accepted runtime artifact is rewritten.
"""
from pathlib import Path
import sys,subprocess,json,hashlib,tempfile,shutil
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';RT=B/'runtime/canonical-023';P=B/'docs/architecture-023-plan.json';p=json.loads(P.read_text());base=p['base_commit'];sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();ref=lambda f:dict(path=str(f.relative_to(R)),sha256=sha(f));assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
from git_reader import BlobSession,_ACTIVE,read_git_bytes
with tempfile.TemporaryDirectory(prefix='ReasLib-canonical-history-')as tmp:
 S=Path(tmp);session=BlobSession(R);token=_ACTIVE.set(session);paths=subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines();inventory={}
 try:
  for path in paths:
   data=read_git_bytes(R,base,path);f=S/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(data);inventory[path]=hashlib.sha256(data).hexdigest()
 finally:_ACTIVE.reset(token);session.close()
 assert all(sha(S/path)==h for path,h in inventory.items())
 (S/'.git').symlink_to(R/'.git',target_is_directory=True);(S/'.lake').mkdir();(S/'.lake/packages').symlink_to(R/'.lake/packages',target_is_directory=True)
 sr=S/'experiment/optlib-merge/runtime';sr.mkdir()
 for f in (B/'runtime').iterdir():
  dest=sr/f.name
  if f.name not in ['expanded-owner-audits','refinement-owner-audits']:dest.symlink_to(f,target_is_directory=f.is_dir());continue
  dest.mkdir()
  for rev in f.iterdir():
   d=dest/rev.name
   if rev.name!='architecture-022':d.symlink_to(rev,target_is_directory=rev.is_dir());continue
   d.mkdir()
   for child in rev.iterdir():(d/child.name).symlink_to(child,target_is_directory=child.is_dir())
 before={kind:set((sr/kind/'architecture-022').iterdir())for kind in ['expanded-owner-audits','refinement-owner-audits']}
 log=RT/'historical-guard-replay.log';cmd=['python3','-B','experiment/optlib-merge/tools/render_merge_reports.py']
 with log.open('w')as out:code=subprocess.call(cmd,cwd=S,stdout=out,stderr=subprocess.STDOUT)
 assert code==0,log.read_text()[-5000:]
 audits=[]
 for kind,old in before.items():
  added=set((sr/kind/'architecture-022').iterdir())-old;assert len(added)==1
  source=added.pop();dest=B/'runtime'/kind/'architecture-022'/source.name;assert not dest.exists();shutil.copytree(source,dest);audits.append(ref(dest/'audit.json'))
 renderer=RT/'historical-renderer';renderer.mkdir(exist_ok=True)
 for filename in ['MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md','docs/merge-statistics.json']:
  dest=renderer/filename;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(S/'experiment/optlib-merge'/filename,dest)
 # Only the four renderer outputs may differ from the exact historical snapshot.
 mutable={'experiment/optlib-merge/'+f for f in ['MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md','docs/merge-statistics.json']}
 assert all(sha(S/path)==h for path,h in inventory.items()if path not in mutable)
 (RT/'historical-snapshot-inventory.json').write_text(json.dumps(dict(base_commit=base,files=inventory),indent=2)+'\n')
 receipt=dict(result='passed',scope='Unchanged architecture-022 guards and original renderer, on complete exact historical Git snapshot; separate from current canonicalization acceptance.',base_commit=base,command=cmd,log=ref(log),snapshot=ref(RT/'historical-snapshot-inventory.json'),tracked_files=len(inventory),audits=audits,original_tools=[dict(path=path,sha256=inventory[path])for path in ['experiment/optlib-merge/tools/'+n for n in ['owner_revisions.py','public_refinement_guard.py','audit_expanded_owners.py','audit_refinement_owners.py','merge_list.py','render_merge_reports.py']]],renderer_outputs=[ref(f)for f in renderer.rglob('*')if f.is_file()])
 (RT/'historical-guard-replay.json').write_text(json.dumps(receipt,indent=2)+'\n');print('PASS unchanged historical guards and renderer',len(inventory),'exact Git blobs')
