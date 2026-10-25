"""One validation's immutable Git-blob read session; never caches live files."""
from contextvars import ContextVar
import os,re,subprocess
_ACTIVE=ContextVar('owner_git_blob_read_session',default=None)

def replacement_refs(root):
 return subprocess.check_output(['git','-C',str(root),'for-each-ref','--format=%(refname) %(objectname)','refs/replace/'])

class BlobSession:
 def __init__(self,root):
  self.root=root.resolve();self.cache={}
  self.replacements=replacement_refs(root)
  self.replace_env=('GIT_REPLACE_REF_BASE' in os.environ,os.environ.get('GIT_REPLACE_REF_BASE'))
  self.batch_enabled=not self.replacements and not self.replace_env[0]
  self.process=subprocess.Popen(['git','-C',str(root),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
 def read(self,commit,path):
  key=(commit,path)
  if key in self.cache:return self.cache[key]
  self.process.stdin.write((commit+':'+path+'\n').encode());self.process.stdin.flush()
  header=self.process.stdout.readline()
  if not header:raise ValueError('Git blob session terminated')
  if header.endswith(b' missing\n'):
   self.cache[key]=None;return None
  parts=header.split()
  if len(parts)!=3:raise ValueError('Malformed Git object response')
  size=int(parts[2]);raw=self.process.stdout.read(size);delimiter=self.process.stdout.read(1)
  if len(raw)!=size or delimiter!=b'\n':raise ValueError('Truncated Git object response')
  # Preserve git-show behavior for non-blob expressions; audited owners are blobs.
  if parts[1]!=b'blob':return slow_git_bytes(self.root,commit,path)
  self.cache[key]=raw;return raw
 def close(self):
  errors=[]
  try:
   if replacement_refs(self.root)!=self.replacements or ('GIT_REPLACE_REF_BASE' in os.environ,os.environ.get('GIT_REPLACE_REF_BASE'))!=self.replace_env:errors.append(ValueError('Git replacement refs/environment changed during validation'))
  except BaseException as error:errors.append(error)
  for stream in (self.process.stdin,self.process.stdout):
   try:stream.close()
   except OSError as error:errors.append(error)
  try:
   code=self.process.wait(timeout=5)
   if code:errors.append(ValueError('Git blob session exited nonzero: '+str(code)))
  except subprocess.TimeoutExpired:
   self.process.kill();self.process.wait();errors.append(ValueError('Git blob session failed to terminate'))
  if errors:raise errors[0]

def slow_git_bytes(root,commit,path):
 result=subprocess.run(['git','-C',str(root),'show',f'{commit}:{path}'],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
 return result.stdout if result.returncode==0 else None

def read_git_bytes(root,commit,path):
 session=_ACTIVE.get()
 if (session is not None and session.batch_enabled and root.resolve()==session.root and re.fullmatch(r'[0-9a-f]{40}',commit)
     and not any(c in path for c in '\n\r\0')):
  return session.read(commit,path)
 return slow_git_bytes(root,commit,path)
