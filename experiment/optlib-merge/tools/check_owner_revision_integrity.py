"""Adversarial read-only checks for owner-migration evidence; never modify actual files."""
from pathlib import Path
from copy import deepcopy
from unittest.mock import patch
import json,hashlib
from owner_revisions import validated_revision,assert_historical_owner,State

ROOT=Path(__file__).resolve().parents[3]
MANIFEST=ROOT/'experiment/optlib-merge/docs/owner-revisions.json'
def sha(data):return hashlib.sha256(data).hexdigest()
def reject(callback):
 try:callback()
 except (ValueError,KeyError):return
 raise AssertionError('Corrupt migration evidence was accepted')
def fake_files(texts=None,blobs=None):
 texts=texts or {};blobs=blobs or {};read_text=Path.read_text;read_bytes=Path.read_bytes
 return patch.object(Path,'read_text',lambda self,*a,**k:texts[self] if self in texts else read_text(self,*a,**k)),patch.object(Path,'read_bytes',lambda self,*a,**k:blobs[self] if self in blobs else read_bytes(self,*a,**k))
def main():
 context=validated_revision(ROOT);assert context is not None
 revision=context[0];checks=[]
 # A current owner cannot acquire a different body even under an otherwise valid revision.
 owner=next(x for x in revision['declaration_owners'] if x['old_file'] is not None and x['new_file'].startswith('ReasLib/'))
 # Source-only revisions need not move an owner. Simulate a real byte mutation
 # and require the current frozen context/inventory to reject it in either case.
 p=ROOT/owner['new_file'];a,b=fake_files(texts={p:p.read_text()+'\n-- changed owner body\n'},blobs={p:p.read_bytes()+b'\n-- changed owner body\n'})
 with a,b:reject(lambda:validated_revision(ROOT))
 checks.append('changed_owner_rejected')
 # Log or history changes after a successful call must fail the next call: no global cache.
 for field in ['checked_records','immutable_historical_artifacts']:
  x=context[2][field][0];p=ROOT/(x['log'] if field=='checked_records' else x['path']);a,b=fake_files(blobs={p:p.read_bytes()+b'\n'})
  with a,b:reject(lambda:validated_revision(ROOT))
  checks.append(field+'_tamper_rejected')
 doc=json.loads(MANIFEST.read_text());bad=deepcopy(doc);bad['revisions'][-1]['status']='pending';a,b=fake_files(texts={MANIFEST:json.dumps(bad)})
 with a,b:reject(lambda:validated_revision(ROOT))
 checks.append('unapproved_revision_rejected')
 # A dependency edit cannot reuse a previously successful consumer context.
 consumer=json.loads((ROOT/context[2]['consumer_context']['path']).read_text());p=ROOT/next(iter(consumer['inputs']));a,b=fake_files(blobs={p:p.read_bytes()+b'\n'})
 with a,b:reject(lambda:validated_revision(ROOT))
 checks.append('changed_consumer_dependency_rejected')
 # A correctly rehashed review for another scope cannot authorize this migration.
 bad=deepcopy(doc);ref=bad['revisions'][-1]['independent_review'];p=ROOT/ref['path'];review=json.loads(p.read_text());review['revision_id']='unrelated-scope';blob=json.dumps(review).encode();ref['sha256']=sha(blob);a,b=fake_files(texts={MANIFEST:json.dumps(bad)},blobs={p:blob})
 with a,b:reject(lambda:validated_revision(ROOT))
 checks.append('rehash_does_not_bypass_scope_binding')
 # Split declarations must be anchored to their actual exported old owner, not an arbitrary blob.
 bad=deepcopy(doc);rev=bad['revisions'][-1];candidate_path=ROOT/rev['candidate']['path'];candidate=json.loads(candidate_path.read_text());name=owner['declaration'];candidate['declaration_owners']=deepcopy(rev['declaration_owners'])
 for x in candidate['declaration_owners']:
  if x['declaration']==name:x['old_file']='ReasLib.lean'
 rev['declaration_owners']=deepcopy(candidate['declaration_owners']);blob=json.dumps(candidate).encode();rev['candidate']['sha256']=sha(blob);review_path=ROOT/rev['independent_review']['path'];review=json.loads(review_path.read_text())
 for x in review['reviewed_files']:
  if x['path']==rev['candidate']['path']:x['sha256']=sha(blob)
 review_blob=json.dumps(review).encode();rev['independent_review']['sha256']=sha(review_blob)
 a,b=fake_files(texts={MANIFEST:json.dumps(bad)},blobs={candidate_path:blob,review_path:review_blob})
 with a,b:reject(lambda:validated_revision(ROOT))
 checks.append('wrong_split_predecessor_rejected')
 # Historical evidence remains immutable even when the newest baseline advances.
 historical=context.chain[0][2]['checked_records'][0];p=ROOT/historical['log'];a,b=fake_files(blobs={p:p.read_bytes()+b'\n'})
 with a,b:reject(lambda:validated_revision(ROOT))
 checks.append('historical_log_tamper_rejected')
 if len(doc['revisions'])>1:
  variants=[('missing_genesis_rejected',doc['revisions'][1:]),('reordered_chain_rejected',list(reversed(doc['revisions'])))]
  for label,revisions in variants:
   bad=deepcopy(doc);bad['revisions']=revisions;a,b=fake_files(texts={MANIFEST:json.dumps(bad)})
   with a,b:reject(lambda:validated_revision(ROOT))
   checks.append(label)
  for key in ['parent_revision','parent_registry']:
   bad=deepcopy(doc);bad['revisions'][-1][key]['sha256']='0'*64;a,b=fake_files(texts={MANIFEST:json.dumps(bad)})
   with a,b:reject(lambda:validated_revision(ROOT))
   checks.append(key+'_corruption_rejected')
  bad=deepcopy(doc);bad['revisions'][-1]['prior_validation']=deepcopy(bad['revisions'][0]['prior_validation']);a,b=fake_files(texts={MANIFEST:json.dumps(bad)})
  with a,b:reject(lambda:validated_revision(ROOT))
  checks.append('mixed_baseline_rejected')
 # An unregistered future batch cannot escape the live Lean inventory check.
 inventory=State.inventory
 def altered_inventory(self):
  result=inventory(self)
  if self.commit is None:result['ReasLib/Unregistered.lean']='0'*64
  return result
 with patch.object(State,'inventory',altered_inventory):reject(lambda:validated_revision(ROOT))
 checks.append('unregistered_source_rejected')
 print(json.dumps({'result':'passed','integrity_checks':checks}))
if __name__=='__main__':main()
