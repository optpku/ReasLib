"""Verify a documentation-only prefix over the exact accepted mathematical tree."""
from pathlib import Path
import json,hashlib,subprocess,sys
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/file-headers-024';sha=lambda b:hashlib.sha256(b).hexdigest()
def ref(f):return dict(path=str(f.relative_to(R)),sha256=sha(f.read_bytes()))
def leading_notices(data):
 text=data.decode();i=0
 while i<len(text):
  if text[i].isspace():i+=1;continue
  if text.startswith('--',i):
   j=text.find('\n',i);i=len(text)if j<0 else j+1;continue
  if text.startswith('/-',i):
   depth=1;i+=2
   while depth:
    if text.startswith('/-',i):depth+=1;i+=2
    elif text.startswith('-/',i):depth-=1;i+=2
    else:i+=1
    assert i<=len(text)
   continue
  break
 return text[:i]

def validate():
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 M=D/'file-headers-024.json';m=json.loads(M.read_text());base=m['base_commit'];from git_reader import BlobSession,_ACTIVE,read_git_bytes
 session=BlobSession(R);token=_ACTIVE.set(session)
 try:
  old=lambda p:read_git_bytes(R,base,p)
  files=m['files'];assert len(files)==370 and len({x['path']for x in files})==370
  expected={'ReasLib.lean'}|{str(f.relative_to(R))for f in (R/'ReasLib').rglob('*.lean')};assert {x['path']for x in files}==expected
  for x in files:
   before=old(x['path']);had='Chenyi Li'in leading_notices(before);assert had==x['chenyi_li_already_attributed']and (not had)==x['chenyi_li_added'];prefix=m['template'].format(module=x['module'],additional_author=''if had else'Authors: Chenyi Li\n').encode();current=(R/x['path']).read_bytes();assert prefix.decode()==x['added_prefix'];assert prefix.startswith(b'/-\n')and prefix.endswith(b'-/\n\n')and prefix.count(b'/-')==prefix.count(b'-/')==1;assert current==prefix+before;assert sha(before)==x['before_sha256']and sha(current)==x['after_sha256']
  assert sum(x['chenyi_li_added']for x in files)==m['author_additions']==323 and m['existing_chenyi_li_notices']==47
  assert all(x['module']==x['path'][:-5].replace('/','.')for x in files)
  execution_state=json.loads((D/'continuous-execution.json').read_text());assert execution_state.pop('file_header_revision')=='file-headers-024';assert execution_state.pop('file_header_checkpoint')=='experiment/optlib-merge/docs/file-headers-024-checkpoint.json';assert execution_state==json.loads(old('experiment/optlib-merge/docs/continuous-execution.json'))
  for name in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json']:
   x=json.loads((D/name).read_text());marker=x.pop('file_header_revision');assert marker['manifest']==str(M.relative_to(R))and marker['non_header_bytes_unchanged'];assert x==json.loads(old('experiment/optlib-merge/docs/'+name))
  source_map=R/'docs/integration/optlib/source-map.json';x=json.loads(source_map.read_text());x.pop('file_header_revision');previous=json.loads(old(str(source_map.relative_to(R))));assert len(x['entries'])==815
  for current,prior in zip(x['entries'],previous['entries']):
   d=current['current_mathematical_destination'];before=prior['current_mathematical_destination']
   if 'formal_owner'in d:
    assert sha((R/d['formal_owner']).read_bytes())==d['formal_owner_sha256'];d['formal_owner_sha256']=before['formal_owner_sha256']
  assert x==previous
  # Every previous validator, contract, frozen source and dependency stays intact.
  changed=set(subprocess.check_output(['git','diff','--name-only','--no-renames',base],cwd=R,text=True).splitlines())
  allowed=expected|{'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+p for p in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+p for p in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','file-headers-024.json','file-headers-024-checkpoint.json','continuous-execution.json']}|{'experiment/optlib-merge/tools/validate_file_headers.py'}
  assert changed<=allowed,changed-allowed
  prior_tools=[p for p in subprocess.check_output(['git','ls-tree','-r','--name-only',base,'experiment/optlib-merge/tools'],cwd=R,text=True).splitlines()if p.endswith('.py')]
  assert all((R/p).read_bytes()==old(p)for p in prior_tools)
  baseline=json.loads((RT/'baseline-validation.json').read_text());assert baseline['result']=='passed'and baseline['base_commit']==base
  for x in baseline['evidence']:
   assert sha((R/x['path']).read_bytes())==x['sha256']
  execution=json.loads((RT/'lean-checks.json').read_text());assert execution['result']=='passed'and len(execution['checks'])==4 and len({x['log']for x in execution['checks']})==4
  for record in execution['checks']:assert record['exit_code']==0 and sha((R/record['log']).read_bytes())==record['log_sha256']and sha((R/record['path']).read_bytes())==record['sha256']
  return dict(result='passed',revision_id='file-headers-024',module_count=370,original_source_ids=815,non_header_bytes_unchanged=True,original_attribution_preserved=True,new_mathematics=0,manifest=ref(M),baseline=ref(RT/'baseline-validation.json'),lean_checks=ref(RT/'lean-checks.json'))
 finally:_ACTIVE.reset(token);session.close()
if __name__=='__main__':
 result=validate();(RT/'validation.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');print('PASS370headers; exact original bytes, source records and attribution retained')
