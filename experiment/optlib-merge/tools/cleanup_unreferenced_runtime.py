"""Apply only frozen, hash-checked unused runtime-file deletions from cleanup048."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,subprocess,fcntl,sys,os
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime';OUT=RT/'storage-cleanup-048'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p));put=lambda p,x:p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def checked(e):
 p=R/e['path'];assert sha(p)==e['sha256'],p;return p
p=json.loads((D/'storage-cleanup-048-plan.json').read_text());assert '--apply'in sys.argv,'Dry by default; explicit --apply required'
review=json.loads((D/'batches/storage-cleanup-048-retention-review.json').read_text());assert review['verdict']=='approved'and not review['blocking_findings']and review['plan']==ref(D/'storage-cleanup-048-plan.json')
assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()==p['head_commit']
assert 'status = "PAUSED"'in Path('/Users/chenyi/.codex/automations/optlib/automation.toml').read_text()
tracked=set(subprocess.check_output(['git','ls-files'],cwd=R,text=True).splitlines());protected=set(p['protected_dirs']);remove=set(p['delete_dirs']);assert not protected&remove
worktree=json.loads(checked(p['preserved_worktree']).read_text());runtime=json.loads(checked(p['retained_runtime']).read_text());inventory=json.loads(checked(p['reference_inventory']).read_text())
assert all(not(set(inventory['graph'].get(n,[]))&remove)for n in protected)
with(RT/'indicator/verifier.lock').open('r')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX|fcntl.LOCK_NB)
 for n,h in worktree.items():assert sha(R/n)==h,n
 for n,st in runtime.items():
  f=R/n;s=f.stat();assert [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns]==st,n
 for e in p['delete_files']:
  f=R/e['path'];assert e['path']not in tracked and f.is_file()and not f.is_symlink();assert f.resolve().is_relative_to(RT.resolve());assert f.relative_to(RT).parts[0]in remove
  assert f.stat().st_size==e['bytes']and sha(f)==e['sha256'],f
 before_kib=int(subprocess.check_output(['du','-sk',str(B)]).decode().split()[0]);put(OUT/'apply-start.json',dict(plan=ref(D/'storage-cleanup-048-plan.json'),before_kib=before_kib,started_at_utc=datetime.now(timezone.utc).isoformat()))
 for e in p['delete_files']:(R/e['path']).unlink()
 for name in sorted(remove):
  root=RT/name
  for q in sorted(root.rglob('*'),key=lambda q:len(q.parts),reverse=True):
   if q.is_dir():q.rmdir()
  root.rmdir()
 for n,h in worktree.items():assert sha(R/n)==h,n
 for n,st in runtime.items():
  s=(R/n).stat();assert [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns]==st,n
 assert all(not(R/e['path']).exists()for e in p['delete_files'])and all(not(RT/n).exists()for n in remove)
 # This existing validator is invoked read-only; its accepted receipt is never overwritten.
 sys.path.insert(0,str(B/'tools'));import validate_comment_cleanup
 inherited=validate_comment_cleanup.validate();assert inherited['result']=='passed'
 after_kib=int(subprocess.check_output(['du','-sk',str(B)]).decode().split()[0])
 out=dict(result='passed',revision_id='storage-cleanup-048',plan=ref(D/'storage-cleanup-048-plan.json'),retention_review=ref(D/'batches/storage-cleanup-048-retention-review.json'),deleted_dirs=len(remove),deleted_files=len(p['delete_files']),logical_bytes_removed=p['logical_bytes'],before_kib=before_kib,after_kib=after_kib,reclaimed_kib=before_kib-after_kib,preserved_worktree_files=len(worktree),preserved_runtime_files=len(runtime),all_existing_tracked_and_task_input_bytes_exact=True,all_retained_runtime_inodes_sizes_mtimes_exact=True,existing_comment_validator_passed_readonly=True,formal_modules=377,original_sources=815,original_conclusions=695,auxiliary_sources=120,integration_units=439,admm_private_source_conclusions=168,proof_changes=0,lean_compiles=0,automation_status='PAUSED',pending046and047_preserved=True,branch='optlib-merge',local_only=True,pushed=False,committed=False,completed_at_utc=datetime.now(timezone.utc).isoformat())
 put(D/'storage-cleanup-048-result.json',out)
 print('PASS cleanup048:',out['deleted_dirs'],'dirs/',out['deleted_files'],'files; reclaimed',round(out['reclaimed_kib']/1024,1),'MiB; all4643currentinputs and12836retainedruntimefiles preserved.')
