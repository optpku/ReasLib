"""Git blob batching equivalence and failure cleanup tests; temporary repos only."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import hashlib,io,json,os,subprocess
from git_reader import BlobSession,_ACTIVE,read_git_bytes,slow_git_bytes

def main():
 checks=[]
 def expect(error,call):
  try:call()
  except error:return
  raise AssertionError('Expected rejection')
 with TemporaryDirectory(prefix='optlib-git-reader-') as folder:
  root=Path(folder)
  def git(*args):return subprocess.check_output(['git','-C',str(root),*args],stderr=subprocess.DEVNULL)
  git('init','-q');git('config','user.name','Read test');git('config','user.email','test@example.invalid')
  for name,body in [('normal',b'a\x00b\xff\n'),('unicode-字',b'unicode'),('newline\nname',b'line')]: (root/name).write_bytes(body)
  git('add','.');git('commit','-qm','one');first=git('rev-parse','HEAD').decode().strip()
  (root/'normal').write_bytes(b'changed');git('add','.');git('commit','-qm','two');second=git('rev-parse','HEAD').decode().strip()
  session=BlobSession(root);token=_ACTIVE.set(session)
  try:
   for commit in [first,second]:
    for name in ['normal','unicode-字','newline\nname','missing','']:
     assert read_git_bytes(root,commit,name)==slow_git_bytes(root,commit,name),(commit,name)
   assert read_git_bytes(root,'HEAD','normal')==slow_git_bytes(root,'HEAD','normal')
   checks.append('actual_blob_tree_missing_unicode_newline_head_equivalence')
   assert ('HEAD','normal') not in session.cache and (first,'newline\nname') not in session.cache
   with patch('git_reader.slow_git_bytes',side_effect=AssertionError('immutable reread')):
    assert read_git_bytes(root,first,'normal')==b'a\x00b\xff\n'
   checks.append('only_immutable_safe_blob_queries_cached')
  finally:_ACTIVE.reset(token);session.close()
  assert _ACTIVE.get() is None and session.process.returncode==0
  checks.append('normal_disposal')
  git('replace',first,second)
  session=BlobSession(root);token=_ACTIVE.set(session)
  try:
   assert not session.batch_enabled
   assert read_git_bytes(root,first,'normal')==slow_git_bytes(root,first,'normal')==b'changed'
   assert not session.cache
  finally:_ACTIVE.reset(token);session.close()
  checks.append('actual_replacement_repository_falls_back_to_git_show')
  git('replace','-d',first)
  with patch.dict(os.environ,{'GIT_REPLACE_REF_BASE':''}):
   session=BlobSession(root);assert not session.batch_enabled;session.close()
  checks.append('set_empty_custom_namespace_disables_batch')
  session=BlobSession(root);git('replace',first,second)
  expect(ValueError,session.close);assert session.process.returncode==0
  checks.append('replacement_mutation_rejected_and_process_disposed')
  git('replace','-d',first)
  session=BlobSession(root)
  with patch.dict(os.environ,{'GIT_REPLACE_REF_BASE':'refs/custom/'}):expect(ValueError,session.close)
  assert session.process.returncode==0;checks.append('replacement_environment_mutation_rejected_and_disposed')
 # Failure cleanup does not need a real process. Both pipes and wait must run.
 class BadPipe:
  def __init__(self):self.closed=False
  def close(self):self.closed=True;raise BrokenPipeError('closed child')
 class Process:
  def __init__(self):self.stdin=BadPipe();self.stdout=io.BytesIO();self.waited=False;self.killed=False
  def wait(self,timeout=None):self.waited=True;return 0
  def kill(self):self.killed=True
 session=object.__new__(BlobSession);session.root=Path('/tmp');session.replacements=b'';session.replace_env=('GIT_REPLACE_REF_BASE' in os.environ,os.environ.get('GIT_REPLACE_REF_BASE'));session.process=Process()
 with patch('git_reader.replacement_refs',return_value=b''):expect(BrokenPipeError,session.close)
 assert session.process.stdin.closed and session.process.stdout.closed and session.process.waited
 checks.append('broken_stdin_still_closes_stdout_and_waits')
 class Hung(Process):
  def wait(self,timeout=None):
   if not self.killed:raise subprocess.TimeoutExpired('fake git',timeout)
   self.waited=True;return -9
 session.process=Hung();session.process.stdin=io.BytesIO()
 with patch('git_reader.replacement_refs',return_value=b''):expect(ValueError,session.close)
 assert session.process.killed and session.process.waited and session.process.stdout.closed
 checks.append('hung_process_killed_reaped_and_rejected')
 print(json.dumps({'result':'passed','checks':checks}))
if __name__=='__main__':main()
