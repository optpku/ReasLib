"""Strict extra admission rules for public APIs refining already accepted sources.

No source admission, original row/unit/gate/anchor edit, historical waiver, or
source-only execution mode is permitted. Normal owner/consumer/export checks
still run in owner_revisions; this supplies the additional refinement proof.
"""
import json,re
from source_resource_guard import public_module_imports,require_public_owner

def verify_public_refinement(root,revision,state,plan,validation,digest,canonical_digest,git_bytes):
 def require(ok,msg):
  if not ok:raise ValueError('Public refinement: '+msg)
 require(plan.get('kind')=='public_refinement','wrong plan kind')
 require(not plan.get('selected_source_ids') and validation['new_source_acceptances']==0,'new coverage forbidden')
 require('proof_source_manifest'not in validation,'source-only waiver forbidden')
 ref=plan['public_refinement_manifest'];require(validation['public_refinement_manifest']==ref,'manifest provenance')
 data=state.read(ref['path']);require(digest(data)==ref['sha256'],'manifest changed');m=json.loads(data)
 require(m['revision_id']==revision['revision_id'] and m['base_commit']==revision['base_commit'],'manifest scope')
 require(m['source_commit']==plan['source_commit'],'original commit')
 require(m['new_public_declarations']==plan['new_public_declarations'],'public scope')
 require(set(m['refined_source_ids'])==set(plan['refined_source_ids']) and len(m['refined_source_ids'])==len(set(m['refined_source_ids'])),'refined IDs')
 # Exact preservation of every source row, decomposition, resource and historical effect.
 olds={};news={}
 for name in ['merge-list.json','integration-units.json','merge-effects.json']:
  path='experiment/optlib-merge/docs/'+name
  before=json.loads(git_bytes(root,revision['base_commit'],path));after=json.loads(state.read(path));olds[name]=before;news[name]=after
  oldrefs=before.pop('public_refinements',[]);newrefs=after.pop('public_refinements',[])
  require(before==after,'existing mapping/units/effects changed: '+name)
  require(newrefs==oldrefs+[ref],'append-only catalog: '+name)
 ledger={x['id']:x for x in news['merge-list.json']['entries']}
 require(len(ledger)==815 and all(x['status']=='merged' for x in ledger.values()),'original coverage')
 contracts={}
 for r in m['original_contracts']:
  raw=state.read(r['path']);require(digest(raw)==r['sha256'],'original contract changed')
  for c in json.loads(raw)['contracts']:contracts[c['source_id']]=c
 bindings=m['bindings'];require({b['source_id']for b in bindings}==set(m['refined_source_ids']) and len(bindings)==len(m['refined_source_ids']),'binding coverage')
 actual_exports={x['name']:x for x in validation['expression_comparison']['added_records']}
 require(set(actual_exports)==set(m['new_public_declarations']),'new export coverage')
 evidence_ref=validation['public_refinement_evidence'];raw=(root/evidence_ref['path']).read_bytes();require(digest(raw)==evidence_ref['sha256'],'evidence changed');e=json.loads(raw)
 require(e['manifest']==ref and e['implementation_commit']==revision['implementation_commit'],'evidence provenance')
 require(e['new_source_acceptances']==0 and e['refined_source_ids']==m['refined_source_ids'],'evidence scope')
 audit_ref=e['full_audit'];raw=(root/audit_ref['path']).read_bytes();require(digest(raw)==audit_ref['sha256'],'audit changed');audit=json.loads(raw)
 require(audit['audited_names']==plan['validation']['audit_names'],'audit scope')
 audited={x['declaration'] for x in audit['contracts_and_axioms']}
 require(len(audited)==len(audit['contracts_and_axioms'])==len(audit['audited_names']) and audited==set(audit['audited_names']),'duplicate or incomplete audit')
 rawref=e['raw_full_audit'];raw=(root/rawref['path']).read_bytes();require(digest(raw)==rawref['sha256'],'raw Lean expression export changed');exprs=json.loads(raw);actual={x['name']:x for x in exprs}
 require(len(actual)==len(exprs) and set(actual)==audited,'raw audit scope')
 for x in audit['contracts_and_axioms']:
  require(x['type_display']==actual[x['declaration']]['type_expr'] and x['axioms']==actual[x['declaration']]['axioms'],'audit differs from Lean output')
 data={x['declaration']:x for x in audit['data_declarations']}
 require(set(data)==set(plan['validation']['data_names']) and len(data)==len(audit['data_declarations']),'data audit coverage')
 for n,x in data.items():
  require(x['body_display']==actual[n]['value_expr'],'incorrect data body')
  if n in plan['new_public_definitions']:require(x['body_display'] is not None,'new definition has no body audit')
 require(set(plan['new_public_definitions'])<=set(data),'new definition body coverage')
 reviewref=validation['public_refinement_contract_review'];raw=(root/reviewref['path']).read_bytes();require(digest(raw)==reviewref['sha256'],'independent contract review changed');review=json.loads(raw)
 require(review['verdict']=='approved' and review['implementation_commit']==revision['implementation_commit'] and review['frozen_plan']==revision['plan'] and review['manifest']==ref,'independent contract review provenance')
 require(review['refined_source_ids']==m['refined_source_ids'] and review['original_contracts']==m['original_contracts'] and review['full_audit']==e['full_audit'] and review['raw_full_audit']==rawref,'independent contract scope/audit')
 require(review['recovery']=={'path':m['recovery_path'],'sha256':digest(state.read(m['recovery_path']))},'independent recovery review')
 require(review['bindings']==bindings,'independent review did not approve exact mapping')
 require(set(m['new_public_declarations'])<=audited,'missing new public audit')
 for x in audit['contracts_and_axioms']:require(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'},'unapproved axiom')
 checked={x['path']:x for x in validation['checked_records'] if x['exit_code']==0}
 require(audit['execution_record'] in validation['certificate_checks'] and audit['execution_record'] in validation['checked_records'],'audit was not executed')
 execution=audit['execution_record'];require(execution['path']==plan['full_audit_source'] and execution['exit_code']==0 and execution['sha256']==digest(state.read(execution['path'])) and execution['log_sha256']==digest((root/execution['log']).read_bytes()),'audit execution mismatch')
 publicowners={x['new_owner']for x in actual_exports.values()}
 require({x['path']for x in m['public_modules']}==publicowners and len(m['public_modules'])==len(publicowners),'incomplete public owner scope')
 for n,x in actual_exports.items():require_public_owner(root,x['new_owner'],n)
 targets=set()
 for b in bindings:
  sid=b['source_id'];require(sid in ledger and sid in contracts,'unknown original source')
  require(b['source_entry_sha256']==canonical_digest(ledger[sid]),'original row changed: '+sid)
  require(b['original_contract_sha256']==canonical_digest(contracts[sid]),'contract binding changed: '+sid)
  require(b['historical_target']==ledger[sid]['target'],'historical anchor changed: '+sid)
  require(b['recovery_declaration'] in audited,'missing recovery audit: '+sid)
  owner=actual[b['recovery_declaration']]['owner'].replace('«','').replace('»','').replace('.','/')+'.lean'
  require(owner==b['recovery_path'],'wrong recovery owner: '+sid)
  require(b['recovery_path'] in checked,'missing recovery execution: '+sid)
  require(b['public_targets'] and set(b['public_targets'])<=set(actual_exports),'unexported target: '+sid)
  targets.update(b['public_targets'])
 require(targets==set(actual_exports),'new API has no source responsibility')
 require(e['usage_example_count']==len(re.findall(r'^example\b',state.read(m['smoke_path']).decode(),re.M))>=m['minimum_usage_examples'],'usage examples missing')
 require(m['smoke_path'] in checked and m['recovery_path'] in checked,'missing new consumers')
 for r in m['public_modules']:
  raw=state.read(r['path']);require(digest(raw)==r['sha256'],'public module changed')
  require(r['path'] in checked,'public module not compiled')
  require(not re.search(r'\b(sorry|admit|axiom|unsafe)\b',raw.decode()),'proof placeholder/axiom')
  # Transitive public dependencies are independently source-hashed by the core compiler.
  seen=set()
  def visit(path):
   if path in seen:return
   seen.add(path);text=state.read(path).decode()
   for dep in public_module_imports(text):
    require('experiment'not in dep and 'OptlibRecovery'not in dep,'public dependency on recovery')
    if dep.startswith('ReasLib.'):visit(dep.replace('.','/')+'.lean')
  visit(r['path'])
 return True
