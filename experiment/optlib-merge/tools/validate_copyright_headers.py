"""Validate copyright-only comment normalization over accepted algorithm025.

The mathematical baseline and original acceptance validators remain immutable.
Every byte after the leading comments is identical to the accepted Git subject.
"""
from pathlib import Path
import json,hashlib,subprocess,sys,re
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/copyright-026'
sha=lambda b:hashlib.sha256(b).hexdigest();ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p.read_bytes()))
from validate_file_headers import leading_notices
from git_reader import BlobSession,_ACTIVE,read_git_bytes

def validate(require_acceptance=True):
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 M=D/'copyright-026.json';m=json.loads(M.read_text());base=m['base_commit'];session=BlobSession(R);token=_ACTIVE.set(session)
 try:
  old=lambda path:read_git_bytes(R,base,path)
  parent=json.loads(old('experiment/optlib-merge/docs/algorithms-025-checkpoint.json'));assert parent['status']=='accepted'
  baseline=json.loads((RT/'baseline-validation.json').read_text());assert baseline['result']=='passed'and baseline['revision_id']=='algorithms-025'
  assert baseline==json.loads(old('experiment/optlib-merge/docs/algorithms-025-validation.json'))
  files=m['files'];expected={'ReasLib.lean'}|{str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')};assert len(files)==len(expected)==370 and {x['path']for x in files}==expected
  old24=json.loads(old('experiment/optlib-merge/docs/file-headers-024.json'));prefixes={x['path']:x['added_prefix']for x in old24['files']}
  for x in files:
   a=old(x['path']);b=(R/x['path']).read_bytes();assert sha(a)==x['before_sha256']and sha(b)==x['after_sha256'];la=leading_notices(a);lb=leading_notices(b);assert la==x['before_leading']and lb==x['after_leading']
   assert a[len(la.encode()):]==b[len(lb.encode()):],'Mathematical/import bytes changed: '+x['path']
   prefix=prefixes[x['path']];assert a.decode().startswith(prefix);rest=a.decode()[len(prefix):];hit=re.match(r'(\s*)(/-\s*\nCopyright[\s\S]*?-/)',rest)
   if hit:
    notice=hit[2];copyright_line=next(line for line in notice.splitlines()if line.startswith('Copyright'));assert copyright_line in lb;author=re.search(r'^Authors?: (.+)$',notice,re.M)
    if author:
     names=author[1];newnames=names if 'Chenyi Li'in names else names+', Chenyi Li';notice=notice[:author.start()]+'Authors: '+newnames+notice[author.end():]
    else:notice=notice[:-2].rstrip()+'\nAuthors: Chenyi Li\n-/'
    assert b.decode()==hit[1]+notice+rest[hit.end():]
   else:
    notice='/-\nCopyright (c) 2026 Chenyi Li. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: Chenyi Li\n-/\n\n';assert b.decode()==notice+rest
   assert 'Copyright (c)'in lb and 'Authors:'in lb and 'Chenyi Li'in lb and 'Module: ReasLib'not in lb and 'Source records:'not in lb
   assert bool(hit)==x['old_copyright_line_preserved']and (not hit)==x['new_copyright']
  assert sum(x['new_copyright']for x in files)==315 and m['original_copyright_notices_preserved']==55
  for name in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json']:
   path='experiment/optlib-merge/docs/'+name;x=json.loads((R/path).read_text());assert x.pop('copyright_header_revision')['revision_id']=='copyright-026';assert x==json.loads(old(path))
  path='docs/integration/optlib/source-map.json';x=json.loads((R/path).read_text());prior=json.loads(old(path));assert x.pop('copyright_header_revision')['revision_id']=='copyright-026'and len(x['entries'])==815
  for e,p in zip(x['entries'],prior['entries']):
   d=e['current_mathematical_destination'];pd=p['current_mathematical_destination']
   if 'formal_owner'in d:assert sha((R/d['formal_owner']).read_bytes())==d['formal_owner_sha256'];d['formal_owner_sha256']=pd['formal_owner_sha256']
  assert x==prior
  path='experiment/optlib-merge/docs/continuous-execution.json';x=json.loads((R/path).read_text());assert x.pop('copyright_header_revision')=='copyright-026'and x==json.loads(old(path))
  allowed=expected|{'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']}
  allold=subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines();assert all((R/path).read_bytes()==old(path)for path in allold if path not in allowed),'Unplanned old file edit'
  checks=json.loads((RT/'lean-checks.json').read_text());assert len(checks)==3
  for c in checks:assert c['exit_code']==0 and sha((R/c['path']).read_bytes())==c['sha256']and sha((R/c['log']).read_bytes())==c['log_sha256']
  assert len({x['log']for x in checks})==3 and any('--run'in x['command']for x in checks)
  result=dict(result='passed',revision_id='copyright-026',kind='copyright_comment_only',base_commit=base,manifest=ref(M),baseline=ref(RT/'baseline-validation.json'),lean_checks=ref(RT/'lean-checks.json'),module_count=370,generic_headers_removed=370,original_copyrights_preserved=55,new_copyrights=315,original_sources=815,new_mathematics=0,all_non_header_bytes_unchanged=True)
  if require_acceptance:
   cp=json.loads((D/'copyright-026-checkpoint.json').read_text());assert cp['status']=='accepted'and cp['validation']==ref(D/'copyright-026-validation.json')and cp['validator']==ref(Path(__file__).resolve())
  return result
 finally:_ACTIVE.reset(token);session.close()
if __name__=='__main__':
 x=validate('--candidate'not in sys.argv);(D/'copyright-026-validation.json').write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n');print('PASS370copyrightheaders; original rights/authors and all mathematical bytes preserved')
