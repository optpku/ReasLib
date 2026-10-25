"""Append-only declaration transport and current validation baselines.

Historical source states are read from the next accepted transaction's base commit.
Frozen contracts, evidence documents and runtime artifacts retain their original hashes.
Only the newest validation describes the live tree. Immutable Git blobs are batched
within one validation call; live files and subsequent calls never share that cache.
"""
from pathlib import Path
import hashlib,json,subprocess,re,fnmatch

def digest(data):return hashlib.sha256(data).hexdigest()
def canonical_digest(value):return digest(json.dumps(value,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode())
from git_reader import read_git_bytes, BlobSession, _ACTIVE

def git_bytes(root,commit,path):return read_git_bytes(root,commit,path)

class State:
 def __init__(self,root,commit=None):
  self.root=root;self.commit=commit;self.cache={}
  self.tracked=set(subprocess.check_output(['git','-C',str(root),'ls-tree','-r','--name-only',commit],text=True).splitlines()) if commit else None
 def read(self,path):
  if self.commit is None:return (self.root/path).read_bytes()
  if path in self.cache:return self.cache[path]
  if path in self.tracked:data=git_bytes(self.root,self.commit,path)
  elif path.startswith(('.lake/packages/','experiment/optlib-merge/runtime/')):data=(self.root/path).read_bytes()
  else:raise ValueError('File missing from accepted historical state: '+path)
  self.cache[path]=data;return data
 def inventory(self):
  if self.commit:
   names={p for p in self.tracked if p.endswith('.lean') and p.startswith(('ReasLib/','Books/','experiment/optlib-merge/tests/'))}|{'ReasLib.lean'}
  else:names={str(p.relative_to(self.root)) for base in ['ReasLib','Books','experiment/optlib-merge/tests'] for p in (self.root/base).rglob('*.lean')}|{'ReasLib.lean'}
  return {p:digest(self.read(p)) for p in names}

class Context(tuple):
 def __new__(cls,revision,files,validation,chain):
  value=super().__new__(cls,(revision,files,validation));value.chain=chain;return value

def _check_state(root,context,state):
 revision,files,validation=context
 for x in files.values():
  if state.commit is None:p=root/x['path'];data=p.read_bytes() if p.exists() else None
  else:data=git_bytes(root,state.commit,x['path'])
  if (digest(data) if data is not None else None)!=x['after_sha256']:raise ValueError('Current revision file changed: '+x['path'])
 if state.inventory()!=validation['current_lean_files']:raise ValueError('Current Lean inventory differs from validated revision')
 for x in validation['current_mapping_snapshots']:
  if digest(state.read(x['path']))!=x['sha256']:raise ValueError('Current source mapping snapshot changed: '+x['path'])

def check_current(root,context):_check_state(root,context,State(root))

def _validate_one(root,revision,state):
 if revision['status']!='accepted':raise ValueError('Owner revision is not accepted')
 evidence={}
 for key in ['plan','validation','independent_review','candidate','prior_validation']:
  ref=revision[key];data=(root/ref['path']).read_bytes()
  if digest(data)!=ref['sha256']:raise ValueError('Owner revision evidence hash mismatch: '+key)
  evidence[key]=json.loads(data)
 plan=evidence['plan'];validation=evidence['validation'];review=evidence['independent_review'];candidate=evidence['candidate']
 for other in [plan,validation,review,candidate]:
  if other['revision_id']!=revision['revision_id'] or other['base_commit']!=revision['base_commit']:raise ValueError('Owner revision scope/base mismatch')
 if review['verdict']!='approved' or review['implementation_commit']!=revision['implementation_commit']:raise ValueError('Owner revision lacks exact independent approval')
 required={(revision[k]['path'],revision[k]['sha256']) for k in ['plan','validation','candidate']}
 if not required<={(x['path'],x['sha256']) for x in review['reviewed_files']}:raise ValueError('Independent review does not bind exact migration evidence')
 if validation['plan']!=revision['plan'] or validation['prior_validation']!=revision['prior_validation']:raise ValueError('Validation provenance mismatch')
 if validation['implementation_commit']!=revision['implementation_commit'] or validation['result']!='passed':raise ValueError('Owner revision validation mismatch')
 context_ref=validation['consumer_context'];raw=(root/context_ref['path']).read_bytes()
 if digest(raw)!=context_ref['sha256']:raise ValueError('Consumer context artifact changed')
 consumer_context=json.loads(raw);context_sha=consumer_context.pop('sha256')
 if digest(json.dumps(consumer_context,sort_keys=True).encode())!=context_sha:raise ValueError('Consumer context digest mismatch')
 for path,expected in consumer_context['inputs'].items():
  if digest(state.read(path))!=expected:raise ValueError('Consumer dependency context changed: '+path)
 source_only='proof_source_manifest' in validation
 if source_only:
  from proof_manifest_guard import verify_source_only_manifest
  prior=evidence['prior_validation']
  fresh_paths=verify_source_only_manifest(root,revision,state,plan,validation,prior,digest,canonical_digest)
  retained=prior['certificate_checks']+prior['architecture_smokes']+prior['book_consumers']+prior['book_import_closure']+[prior['legacy_orbit_contract']]
 for record in validation['certificate_checks']+validation['architecture_smokes']+validation['book_consumers']+validation['book_import_closure']+[validation['legacy_orbit_contract']]:
  if source_only and (record['path'] in fresh_paths or record in retained):continue
  if record.get('run_context_sha256')!=context_sha:raise ValueError('Consumer evidence has no matching frozen dependency context')
 comparison=validation['expression_comparison']
 if not comparison['all_types_and_data_definitionally_equal']:raise ValueError('No full type/data transport')
 for item in validation['expression_export_artifacts']:
  if digest((root/item['path']).read_bytes())!=item['sha256']:raise ValueError('Expression export artifact changed: '+item['path'])
 kernel=validation.get('kernel_transport')
 if comparison['kernel_defeq_obligations']:
  if not kernel:raise ValueError('Missing kernel transport')
  log=(root/kernel['log']).read_text()
  if kernel['before_json_sha256']!=validation['expression_inputs']['before']['sha256'] or kernel['after_json_sha256']!=validation['expression_inputs']['after']['sha256']:raise ValueError('Kernel input mismatch')
  if kernel['exit_code']!=0 or digest((root/kernel['path']).read_bytes())!=kernel['sha256'] or digest((root/kernel['log']).read_bytes())!=kernel['log_sha256']:raise ValueError('Kernel evidence mismatch')
  if {s.strip() for s in log.splitlines() if s.startswith('KERNEL_DEFEQ_OK ')}!={'KERNEL_DEFEQ_OK '+s for s in comparison['kernel_defeq_obligations']}:raise ValueError('Kernel obligation mismatch')
 added=set(comparison.get('added',[]));allowed=set(plan.get('new_public_declarations',[]))
 if added!=allowed or comparison.get('missing'):raise ValueError('Unplanned public declaration addition/removal')
 selected=set(plan.get('selected_source_ids',[]))
 import merge_list
 ledger=json.loads(state.read('experiment/optlib-merge/docs/merge-list.json'))
 units=json.loads(state.read('experiment/optlib-merge/docs/integration-units.json'))
 inventory=json.loads(state.read('experiment/optlib-merge/docs/source-inventory.json'))
 merge_list.validate(ledger,inventory);merge_list.validate_units(units,ledger)
 before=json.loads(git_bytes(root,revision['base_commit'],'experiment/optlib-merge/docs/merge-list.json'))
 after=json.loads(state.read('experiment/optlib-merge/docs/merge-list.json'));old={x['id']:x for x in before['entries']};new={x['id']:x for x in after['entries']}
 if set(old)!=set(new) or len(new)!=815:raise ValueError('Source identities lost or added')
 actual=set()
 for sid,row in new.items():
  previous=old[sid]
  if row['source_identity']!=previous['source_identity'] or row['source']!=previous['source']:raise ValueError('Original source changed: '+sid)
  if row['status']!=previous['status']:
   if previous['status']=='merged' or row['status']!='merged':raise ValueError('Unexpected source status transition: '+sid)
   actual.add(sid)
  if sid not in selected:
   if row['target']['commit']!=previous['target']['commit'] or row['target']['declarations']!=previous['target']['declarations']:raise ValueError('Existing source implementation anchor changed')
   for key,record in previous['verification'].items():
    if row['verification'][key]['status']!=record['status'] or not set(record['evidence'])<=set(row['verification'][key]['evidence']):raise ValueError('Prior source gate weakened: '+sid)
 if actual!=selected:raise ValueError('Source coverage differs from frozen selection')
 refinement_verified=False
 if plan.get('kind')=='public_refinement':
  from public_refinement_guard import verify_public_refinement
  refinement_verified=verify_public_refinement(root,revision,state,plan,validation,digest,canonical_digest,git_bytes)
 if not selected:
  if validation['source_counts_before']!=validation['source_counts_after'] or validation['new_source_acceptances']!=0:raise ValueError('Directory revision changed coverage')
 else:
  if validation['new_source_acceptances']!=len(selected):raise ValueError('Incorrect source acceptance count')
  source_review_ref=validation['source_contract_review'];data=(root/source_review_ref['path']).read_bytes()
  if digest(data)!=source_review_ref['sha256']:raise ValueError('Source review hash mismatch')
  source_review=json.loads(data)
  if source_review['verdict']!='approved' or set(source_review['source_ids'])!=selected:raise ValueError('New sources lack exact contract approval')
  if source_review['implementation_commit']!=revision['implementation_commit'] or source_review['frozen_plan']!=revision['plan']:raise ValueError('Source approval belongs to another implementation/plan')
  for key in ['original_contract','recovery','fulltype_axiom_audit']:
   ref=source_review[key]
   if digest(state.read(ref['path']))!=ref['sha256']:raise ValueError('Source approval input changed: '+key)
  expected_counts={label:sum(x['status']=='merged' for x in rows) for label,rows in [('before',old.values()),('after',new.values())]}
  if validation['source_counts_before']['merged']!=expected_counts['before'] or validation['source_counts_after']['merged']!=expected_counts['after']:raise ValueError('Source count evidence mismatch')
 files={x['path']:x for x in revision['file_changes']}
 if len(files)!=len(revision['file_changes']) or candidate['file_changes']!=revision['file_changes'] or candidate['declaration_owners']!=revision['declaration_owners']:raise ValueError('Candidate mismatch')
 actual_changes=set(subprocess.check_output(['git','-C',str(root),'diff','--name-only','--no-renames',revision['base_commit'],revision['implementation_commit']],text=True).splitlines())
 if actual_changes!=set(files):raise ValueError('Committed write set differs from candidate')
 for x in plan['file_changes']:
  record=files[x['path']]
  if record['before_sha256']!=x['before_sha256'] or record['after_sha256']!=x['candidate_sha256']:raise ValueError('Frozen plan mismatch')
 planned={x['path'] for x in plan['file_changes']}
 for name in set(files)-planned:
  if not any(fnmatch.fnmatchcase(name,p) for p in plan['auxiliary_write_set']):raise ValueError('Unplanned path: '+name)
 for x in files.values():
  for commit,key in [(revision['base_commit'],'before_sha256'),(revision['implementation_commit'],'after_sha256')]:
   data=git_bytes(root,commit,x['path'])
   if (digest(data) if data is not None else None)!=x[key]:raise ValueError('Committed file hash mismatch: '+x['path'])
 for x in validation['checked_records']:
  if x['exit_code']!=0 or digest(state.read(x['path']))!=x['sha256'] or digest((root/x['log']).read_bytes())!=x['log_sha256']:raise ValueError('Compile evidence changed: '+x['path'])
 for x in validation['immutable_historical_artifacts']:
  if digest((root/x['path']).read_bytes())!=x['sha256']:raise ValueError('Historical contract/evidence changed: '+x['path'])
 exports={x['name']:x for x in comparison['records']}
 added_exports={x['name']:x for x in comparison.get('added_records',[])}
 if set(added_exports)!=added:raise ValueError('New declarations lack exact after-export evidence')
 for owner in revision['declaration_owners']:
  name=owner['declaration'];source=owner['old_file'];target=owner['new_file']
  if name in added_exports:
   if source is not None or target!=added_exports[name]['new_owner']:raise ValueError('New declaration owner mismatch: '+name)
   if not selected and not refinement_verified:raise ValueError('New public declaration has no source acceptance or strictly verified public refinement')
  elif name in exports:
   if exports[name]['old_owner']!=source or exports[name]['new_owner']!=target:raise ValueError('Owner differs from exported environment: '+name)
  elif source!=target:raise ValueError('Moved declaration lacks exported evidence: '+name)
  elif source in files:
   before=git_bytes(root,revision['base_commit'],source);after=git_bytes(root,revision['implementation_commit'],target)
   if before is None:raise ValueError('Unexported new declaration: '+name)
   def body(text):return '\n'.join(line for line in text.decode().splitlines() if line.strip() and not re.match(r'^\s*(?:public\s+)?import\s+',line))
   if body(before)!=body(after):raise ValueError('Unexported adapter changed beyond imports: '+name)
 pairs=[(x['declaration'],x['new_file']) for x in revision['declaration_owners']]
 if len(pairs)!=len(set(pairs)):raise ValueError('Duplicate declaration owner')
 context=(revision,files,validation);_check_state(root,context,state);return context

GENESIS_SHA256='36a5f1535971d1f078395212437675ecd9df9c9ff5ec32661d3faa05a481c6b7'
REGISTRY='experiment/optlib-merge/docs/owner-revisions.json'
def ancestor(root,a,b):
 if subprocess.call(['git','-C',str(root),'merge-base','--is-ancestor',a,b],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)!=0:raise ValueError('Non-ancestral transaction commits')

def _validated_revision_body(root):
 path=root/'experiment/optlib-merge/docs/owner-revisions.json'
 if not path.exists():return None
 doc=json.loads(path.read_text());revisions=doc['revisions'];ids=[r['revision_id'] for r in revisions]
 if not revisions or len(ids)!=len(set(ids)):raise ValueError('Empty or duplicated revision chain')
 if canonical_digest(revisions[0])!=GENESIS_SHA256 or 'parent_revision' in revisions[0] or 'parent_registry' in revisions[0]:raise ValueError('Accepted genesis changed or chain truncated')
 chain=[]
 for i,revision in enumerate(revisions):
  ancestor(root,revision['base_commit'],revision['implementation_commit'])
  if i:
   ancestor(root,revisions[i-1]['implementation_commit'],revision['base_commit'])
   parent=revision['parent_revision'];previous=revisions[i-1]
   if parent!={'revision_id':previous['revision_id'],'sha256':canonical_digest(previous)}:raise ValueError('Revision parent mismatch')
   if revision['prior_validation']!=previous['validation']:raise ValueError('Revision baseline mismatch')
   stored=git_bytes(root,revision['base_commit'],'experiment/optlib-merge/docs/owner-revisions.json');ref=revision['parent_registry']
   if stored is None or digest(stored)!=ref['sha256'] or ref['commit']!=revision['base_commit'] or ref['path']!=REGISTRY:raise ValueError('Parent registry snapshot mismatch')
   if json.loads(stored)['revisions']!=revisions[:i]:raise ValueError('Historical registry prefix rewritten or reordered')
  state=State(root,revisions[i+1]['base_commit'] if i+1<len(revisions) else None)
  chain.append(_validate_one(root,revision,state))
 latest=chain[-1];result=Context(*latest,chain);check_current(root,result);return result

def validated_revision(root):
 # Commit blobs are immutable. A round owns one reader/cache, disposed even on failure.
 # Current State(None), context inputs, runtime evidence and packages remain freshly read.
 session=BlobSession(root);token=_ACTIVE.set(session)
 try:result=_validated_revision_body(root)
 except BaseException:
  _ACTIVE.reset(token)
  try:session.close()
  except BaseException:pass # Preserve the primary validation failure, after attempting all cleanup.
  raise
 else:
  _ACTIVE.reset(token);session.close()
  return result

def assert_historical_owner(root,current_path,implementation_commit,current_text=None,declarations=(),context=None):
 current=(root/current_path).read_text().encode() if current_text is None else current_text.encode()
 if git_bytes(root,implementation_commit,current_path)==current:return
 try:
  context=context if context is not None else validated_revision(root)
  if context is None or not declarations:raise ValueError('Changed owners require an accepted revision and explicit declaration mappings')
  for name in declarations:
   path=current_path;data=current;matched=False
   for revision,files,validation in reversed(context.chain):
    if git_bytes(root,implementation_commit,path)==data:matched=True;break
    changed=files.get(path)
    if changed and digest(data)!=changed['after_sha256']:raise ValueError('Current owner differs from accepted revision')
    owner=next((x for x in revision['declaration_owners'] if x['declaration']==name and x['new_file']==path),None)
    if changed and owner is None:raise ValueError('Changed owner lacks declaration transport: '+name)
    if owner:
     predecessor=owner['old_file']
     if changed and predecessor not in changed['historical_paths']:raise ValueError('Predecessor outside frozen transport')
     old=git_bytes(root,revision['base_commit'],predecessor)
     if old is None:raise ValueError('Declaration not present at earlier revision: '+name)
     path=predecessor;data=old
   if not matched and git_bytes(root,implementation_commit,path)!=data:raise ValueError('No exact original implementation anchor for '+name)
 except (OSError,KeyError,ValueError) as error:
  raise ValueError(current_path+': implementation changed without a validated owner revision: '+str(error)) from error
