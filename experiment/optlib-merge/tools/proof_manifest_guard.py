"""Draft source-only manifest validation to add after architecture-002 acceptance."""
import json,hashlib,re

def verify_source_only_manifest(root,revision,state,plan,validation,prior,digest,canonical_digest):
 ref=validation['proof_source_manifest'];raw=(root/ref['path']).read_bytes()
 if digest(raw)!=ref['sha256']:raise ValueError('Fresh proof manifest changed')
 m=json.loads(raw)
 if m['kind']!='source_only_new_proof_dag' or plan['kind']!='source_only_canonical_integration' or m['revision_id']!=revision['revision_id']:raise ValueError('Wrong source-only manifest scope')
 if plan['public_new'] or plan['public_new_definitions'] or plan.get('new_public_declarations'):raise ValueError('Source-only transaction changes public API')
 if m['plan']!=revision['plan'] or m['baseline_validation']!=revision['prior_validation'] or m['baseline_consumer_context']!=prior['consumer_context'] or validation['consumer_context']!=prior['consumer_context']:raise ValueError('Mixed proof/baseline contexts')
 if digest(state.read(m['compiler']['path']))!=m['compiler']['sha256']:raise ValueError('Fresh proof compiler changed')
 for path,h in m['inputs'].items():
  if digest(state.read(path))!=h:raise ValueError('Fresh proof input changed: '+path)
 for bound in [m['compiler'],m['import_parser'],m['plan'],m['baseline_validation'],m['baseline_consumer_context']]:
  if m['inputs'].get(bound['path'])!=bound['sha256']:raise ValueError('Unbound manifest authority input')
 old=prior['current_lean_files'];new=m['new_current_lean_files']
 expected_new={x['path']:x['sha256'] for x in plan['new_lean_files']}
 if new!=expected_new or set(old)&set(new):raise ValueError('Unplanned fresh proof files')
 if any(not p.startswith('experiment/optlib-merge/tests/') or not p.endswith('.lean') or '..' in p.split('/') for p in new):raise ValueError('New public/Books file in source-only transaction')
 if state.inventory()!=old|new or validation['current_lean_files']!=old|new:raise ValueError('Old source changed or unregistered new proof')
 if canonical_digest(old)!=m['baseline_source_inventory_sha256']:raise ValueError('Wrong baseline source inventory')
 if validation['core']!=prior['core'] or validation['book_consumers']!=prior['book_consumers'] or validation['book_import_closure']!=prior['book_import_closure'] or validation['legacy_orbit_contract']!=prior['legacy_orbit_contract']:raise ValueError('Old core/Book proof record replaced in source-only transaction')
 all_records=validation['certificate_checks']+validation['architecture_smokes']+validation['book_consumers']+validation['book_import_closure']+[validation['legacy_orbit_contract']]
 prior_records=prior['certificate_checks']+prior['architecture_smokes']+prior['book_consumers']+prior['book_import_closure']+[prior['legacy_orbit_contract']]
 fresh=[x for x in all_records if x not in prior_records]
 for key in ['certificate_checks','architecture_smokes']:
  retained=[x for x in validation[key] if x in prior[key]]
  if retained!=prior[key]:raise ValueError('Old consumer records must remain exactly unchanged')
 sources={**new,**plan['generated_audit_sources']}
 runtime_prefix=ref['path'].rsplit('/',1)[0]+'/'
 if any(not p.startswith(runtime_prefix) or not p.endswith('.lean') or '..' in p.split('/') for p in plan['generated_audit_sources']):raise ValueError('Audit outside fresh runtime prefix')
 if len(fresh)!=len(sources) or {x['path'] for x in fresh}!=set(sources):raise ValueError('Missing or extra fresh proof record')
 old_verified={x['path'] for x in prior['checked_records']}
 external_context=json.loads((root/prior['consumer_context']['path']).read_bytes());external={}
 for path in external_context['inputs']:
  if path.startswith('.lake/packages/') and path.endswith('.lean'):external['/'.join(path.split('/')[3:])[:-5].replace('/','.')]=path
 modules={p[:-5].replace('/','.'):p for p in old|new}
 for p in old:
  if p.startswith('Books/'):modules[p[6:-5].replace('/','.')]=p
 from proof_imports import imports
 computed={}
 for path,h in sources.items():
  if m['inputs'].get(path)!=h or digest(state.read(path))!=h:raise ValueError('Fresh source absent from manifest')
  text=state.read(path).decode()
  if re.search(r'\b(?:sorry|sorryAx|admit|axiom)\b',text):raise ValueError('Fresh proof contains forbidden placeholder/axiom')
  deps=[]
  for name in imports(text):
   if name in modules:
    target=modules[name]
    if target not in sources and target not in old_verified:raise ValueError('Unverified baseline module imported')
    deps.append(target)
   elif name not in external:raise ValueError('Unknown fresh import')
  computed[path]=deps
 if computed!=m['import_dag'] or set(m['compile_order'])!=set(sources) or len(m['compile_order'])!=len(sources):raise ValueError('Fresh proof DAG differs from actual imports')
 position={p:i for i,p in enumerate(m['compile_order'])}
 for p,deps in computed.items():
  if any(dep in position and position[dep]>=position[p] for dep in deps):raise ValueError('Fresh proof DAG not compiled in dependency order')
 for x in fresh:
  if x not in validation['checked_records'] or digest((root/x['log']).read_bytes())!=x['log_sha256']:raise ValueError('Fresh proof missing from checked records or actual log changed')
  expected=['lake','env','lean','-DrelaxedAutoImplicit=false','-o',str(__import__('pathlib').Path('.lake/build/lib/lean')/__import__('pathlib').Path(x['path']).with_suffix('.olean')),x['path']]
  if x['proof_source_manifest_sha256']!=ref['sha256'] or x['sha256']!=sources[x['path']] or x['exit_code']!=0 or x['command']!=expected:raise ValueError('Fresh proof evidence not bound to exact command/source/manifest')
 # Full type, data body and axiom audits remain required independently of compile0.
 audit_ref=validation['fresh_proof_audit'];data=(root/audit_ref['path']).read_bytes()
 if digest(data)!=audit_ref['sha256']:raise ValueError('Fresh type/data audit changed')
 audit=json.loads(data)
 if audit['proof_source_manifest']!=ref or set(audit['audited_names'])!=set(plan['validation']['audit_names']):raise ValueError('Incomplete fresh audit declaration set')
 records=audit['contracts_and_axioms']
 if {x['declaration'] for x in records}!=set(audit['audited_names']) or len(records)!=len(audit['audited_names']):raise ValueError('Missing fresh full-type/axiom result')
 if any(not x['type_display'].strip() or '⋯' in x['type_display'] or not set(x['axioms'])<={'propext','Classical.choice','Quot.sound'} for x in records):raise ValueError('Incomplete/unsafe fresh type/axiom audit')
 bodies=audit['data_declarations']
 if {x['declaration'] for x in bodies}!=set(plan['validation']['data_names']) or len(bodies)!=len(plan['validation']['data_names']):raise ValueError('Missing original data body/schema audit')
 if any(not x['body_display'].strip() or '⋯' in x['body_display'] for x in bodies):raise ValueError('Incomplete fresh data body')
 executed=audit['execution_record']
 if executed not in fresh or executed['path'] not in plan['generated_audit_sources']:raise ValueError('Fresh full audit lacks actual manifested execution record')
 output=(root/executed['log']).read_text()
 if '⋯' in output:raise ValueError('Elided audit log')
 parsed=[];cursor=0
 for name in plan['validation']['audit_names']:
  match=re.search(re.escape("'"+name+"'")+r' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)',output[cursor:])
  if not match:raise ValueError('Named full-type/axiom result missing from actual log')
  axioms=[re.sub(r'\.\{[^}]*\}','',x.strip()) for x in (match[1] or '').split(',') if x.strip()]
  parsed.append({'declaration':name,'type_display':output[cursor:cursor+match.start()].strip(),'axioms':axioms});cursor+=match.end()
 if parsed!=records:raise ValueError('Structured type/axiom audit differs from actual Lean log')
 parsed_data=[]
 for name in plan['validation']['data_names']:
  match=re.search('BEGIN_DATA_'+re.escape(name)+r'\n(.*?)\nEND_DATA_'+re.escape(name),output,re.S)
  if not match:raise ValueError('Named data body absent from actual Lean log')
  parsed_data.append({'declaration':name,'body_display':match[1]})
 if parsed_data!=bodies:raise ValueError('Structured data audit differs from actual Lean log')
 review_ref=validation['source_contract_review'];review=json.loads((root/review_ref['path']).read_bytes())
 if review['fulltype_axiom_audit']!={'path':executed['log'],'sha256':executed['log_sha256']}:raise ValueError('Source review bound to another full audit log')
 if review['recovery']!={'path':plan['recovery'],'sha256':digest(state.read(plan['recovery']))}:raise ValueError('Source review bound to another Recovery')
 original=review['original_contract'];contract=json.loads((root/original['path']).read_bytes())
 if contract['source_commit']!=plan['source_commit'] or contract['source_path']!=plan['source_path'] or contract['source_sha256']!=plan['source_sha256']:raise ValueError('Original source identity differs from frozen source-only plan')
 if not set(plan['selected_source_ids'])<={x['source_id'] for x in contract['contracts']}:raise ValueError('Missing selected original source contracts')
 mapping={x['source_id']:x for x in plan['mapping']}
 selected=set(plan['selected_source_ids'])
 if len(mapping)!=len(plan['mapping']) or set(mapping)!=selected:raise ValueError('Missing/duplicate selected recovery mapping')
 must_audit={mapping[s]['recovery_declaration'] for s in selected}
 if not must_audit<=set(plan['validation']['audit_names']):raise ValueError('Selected source missing full-type/axiom audit')
 originals={x['source_id']:x for x in contract['contracts']}
 data_kinds={'def','abbrev','structure','class','instance','opaque','inductive'}
 if any(mapping[s]['source_kind']!=originals[s]['kind'] for s in selected):raise ValueError('Source kind changed in recovery mapping')
 must_data={mapping[s]['recovery_declaration'] for s in selected if originals[s]['kind'] in data_kinds}
 if not must_data<=set(plan['validation']['data_names']):raise ValueError('Selected source data body/schema not audited')
 # The final independent source review additionally binds the actual original
 # contracts, Recovery and raw audit log; `_validate_one` checks those exact refs.
 return {x['path'] for x in fresh}
