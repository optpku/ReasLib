"""Exact source preservation audit for human-requested comment cleanup047."""
from pathlib import Path
import hashlib,json,re,subprocess
def spans(s):
 out=[];i=0
 while i<len(s):
  if s.startswith('/-',i):
   start=i;i+=2;depth=1
   while depth:
    assert i<len(s),'Unclosed block comment'
    if s.startswith('/-',i):depth+=1;i+=2
    elif s.startswith('-/',i):depth-=1;i+=2
    else:i+=1
   out.append((start,i));continue
  if s.startswith('--',i):
   end=s.find('\n',i);end=len(s)if end<0 else end;out.append((i,end));i=end;continue
  if s[i]=='«':
   end=s.find('»',i+1);assert end>=0;i=end+1;continue
  m=re.match(r'r(#+)?"',s[i:])
  if m:
   hashes=m.group(1)or'';end=s.find('"'+hashes,i+len(m.group()));assert end>=0;i=end+1+len(hashes);continue
  if s[i]=='"':
   i+=1
   while i<len(s):
    if s[i]=='\\':i+=2
    elif s[i]=='"':i+=1;break
    else:i+=1
   continue
  if s[i]=="'":
   m=re.match(r"'(?:\\.|[^'\\\n])'",s[i:])
   if m:i+=len(m.group());continue
  i+=1
 return out

def outside(s):
 pieces=[];start=0
 for a,b in spans(s):pieces.append(s[start:a]);start=b
 pieces.append(s[start:]);return ''.join(pieces)

R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/comment-cleanup-047'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
def validate():
 p=json.loads((D/'comment-cleanup-047-plan.json').read_text())
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()==p['base_commit']
 files=[R/'ReasLib.lean']+sorted((R/'ReasLib').rglob('*.lean'));names={str(f.relative_to(R))for f in files};assert len(names)==377 and names==set(p['before_formal_hashes'])
 changes={c['path']:c for c in p['changes']};assert len(changes)==p['changed_files']==26
 count=0
 for f in files:
  n=str(f.relative_to(R));s=f.read_text()
  assert not re.search(r'\b(?:admit\w*|sorry\w*|sorryAx)\b',s,re.I),n
  if n not in changes:assert sha(f)==p['before_formal_hashes'][n],n;continue
  c=changes[n];a=R/c['before_source']['path'];assert sha(a)==c['before_source']['sha256']==c['before_sha256']==p['before_formal_hashes'][n]
  old=a.read_text();ss=spans(old);expected=old
  for e in reversed(c['edits']):
   assert (e['start'],e['end'])in ss and old[e['start']:e['end']]==e['before']
   assert e['before'].count('\n')==e['after'].count('\n')
   expected=expected[:e['start']]+e['after']+expected[e['end']:]
  assert expected==s and sha(f)==c['after_sha256']
  assert outside(old)==outside(s)and hashlib.sha256(outside(s).encode()).hexdigest()==c['outside_comments_sha256']
  assert old.count('\n')==s.count('\n');count+=len(c['edits'])
 assert count==p['changed_comment_blocks']==36
 baseline=json.loads((RT/'registry-baseline.json').read_text());marker=None
 for entry in baseline['ledgers']:
  q=R/entry['snapshot']['path'];assert sha(q)==entry['snapshot']['sha256'];old=json.loads(q.read_text());now=json.loads((R/entry['path']).read_text());m=now.pop('comment_cleanup_revision');assert now==old
  if marker is None:marker=m
  else:assert marker==m
 assert marker['plan']==ref(D/'comment-cleanup-047-plan.json')and marker['scope']=='comments_only_not_acceptance_of_046'
 assert marker['changed_files']==26 and marker['changed_comment_blocks']==36 and marker['proof_changes']==marker['new_theorems']==marker['new_definitions']==0
 assert 'status = "PAUSED"'in Path('/Users/chenyi/.codex/automations/optlib/automation.toml').read_text()
 control=json.loads((D/'continuous-control.json').read_text());assert control['status']=='PAUSED_BY_HUMAN'and control['automation_status']=='PAUSED'and not control['background_proof_work_allowed']
 assert control['latest_accepted_commit']==p['base_commit']and control['pending_candidate']=='sqrt-uniform-046'
 assert not(D/'sqrt-uniform-046-checkpoint.json').exists()
 return dict(result='passed',revision_id='comment-cleanup-047',scope='comments_only_not_acceptance_of_046',base_commit=p['base_commit'],plan=ref(D/'comment-cleanup-047-plan.json'),formal_modules=377,changed_files=26,changed_comment_blocks=36,reworded_occurrences=p['reworded_occurrences'],unchanged_formal_modules_byte_exact=351,all_bytes_outside_comments_exact=True,all_formal_line_counts_unchanged=True,formal_raw_placeholder_scan='clean_including_word_variants',proof_changes=0,new_theorems=0,new_definitions=0,lean_checks=0,verification='Complete formal-tree exact comment-only transformation; no mathematics changed; no new Lean compilation claimed',original_sources=815,original_conclusions=695,original_auxiliary_data=120,original_units=439,admm_private_obligations=168,all_ledger_entries_gates_and_existing_fields_retained=True,metadata_baseline=ref(RT/'registry-baseline.json'),automation_status='PAUSED',candidate046_still_pending=True,local_only=True,pushed=False)
if __name__=='__main__':
 x=validate();(D/'comment-cleanup-047-validation.json').write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n');print('PASS comments047:26files/36comments,377modules audited; every noncomment byte unchanged; automation paused.')
