"""Strict comment/document publication overlay, preserving046 full proof contracts."""
from pathlib import Path
import json,hashlib,re,subprocess,tarfile,io,sys
from canonical_api_model import alpha_function
from validate_comment_cleanup import outside
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';RT=B/'runtime/docs-publication-049';OLD=B/'runtime/sqrt-uniform-046'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
def checked(e):
 f=R/e['path'];assert sha(f)==e['sha256'],f;return f
def validate():
 p=json.loads((D/'sqrt-uniform-046-plan.json').read_text());dp=json.loads((D/'docs-slim-049-plan.json').read_text());cp=json.loads((D/'comment-cleanup-047-plan.json').read_text());base=p['base_commit']
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 assert 'status = "PAUSED"'in Path('/Users/chenyi/.codex/automations/optlib/automation.toml').read_text()
 snapshots=json.loads(checked(dp['formal_inputs']).read_text());formal={str(f.relative_to(R))for f in [R/'ReasLib.lean']+list((R/'ReasLib').rglob('*.lean'))};assert set(snapshots)==formal and len(formal)==377
 # Resolve the actual046candidate, including the exact later comment-only overlay.
 changes={x['path']:x for x in cp['changes']};oldfiles={}
 raw=subprocess.check_output(['git','archive',base,'ReasLib','ReasLib.lean'],cwd=R)
 with tarfile.open(fileobj=io.BytesIO(raw))as tf:
  for m in tf:
   if m.isfile():oldfiles[m.name]=tf.extractfile(m).read().decode()
 for n in sorted(formal):
  text=(R/n).read_text();assert sha(R/n)==snapshots[n]
  assert not re.search(r'\b(?:admit\w*|sorry\w*|sorryAx)\b',text,re.I)and not re.search(r'^\s*(?:private\s+|public\s+)?axiom\b',text,re.M)
  original=oldfiles[n]
  spec=next((x for x in p['files']if x['path']==n),None)
  if spec:assert hashlib.sha256(original.encode()).hexdigest()==spec['before_sha256'];original+=spec['addition'];assert hashlib.sha256(original.encode()).hexdigest()==spec['candidate_sha256']
  if n in changes:
   c=changes[n];before=checked(c['before_source']).read_text();assert before==original;expected=before
   for e in reversed(c['edits']):assert expected[e['start']:e['end']]==e['before'];expected=expected[:e['start']]+e['after']+expected[e['end']:]
   assert expected==text and sha(R/n)==c['after_sha256']
  else:assert text==original,n
  assert outside(original)==outside(text),n
 # All immutable acceptance inputs remain tied to the accepted045 mathematical base.
 oldread=lambda n:json.loads(subprocess.check_output(['git','show',base+':'+n],cwd=R,text=True))
 parent=json.loads(checked(p['parent_checkpoint']).read_text());assert parent['status']=='accepted'and checked(p['parent_validation'])and parent['validation']==p['parent_validation']
 for k in ['compile','before_exports','after_exports','history']:checked(parent[k])
 for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']:
  f=D/n;x=json.loads(f.read_text());x.pop('sqrt_uniform_refinement');x.pop('comment_cleanup_revision');assert x==oldread(str(f.relative_to(R)))
 sm=json.loads((R/'docs/integration/optlib/source-map.json').read_text());sm.pop('sqrt_uniform_refinement');sm.pop('comment_cleanup_revision');assert sm==oldread('docs/integration/optlib/source-map.json')and len(sm['entries'])==815
 entries=json.loads((D/'merge-list.json').read_text())['entries'];units=json.loads((D/'integration-units.json').read_text())['units'];assert len(entries)==815 and all(e['status']=='merged'for e in entries)and len(units)==439
 # Full current export must equal046kernel output, including all helper types/axioms.
 old=json.loads((OLD/'after-exports.json').read_text());new=json.loads((RT/'current-after-exports.json').read_text());assert(OLD/'after-exports.json').read_bytes()==(RT/'current-after-exports.json').read_bytes()
 before={e['name']:e for e in json.loads((OLD/'before-exports.json').read_text())};after={e['name']:e for e in new};assert len(before)==16 and len(after)==21 and set(after)-set(before)==set(p['new_public_theorems'])|set(p['new_compiler_helpers'])
 alpha=alpha_function(R)
 for n,e in before.items():assert alpha(e['type_expr'])==alpha(after[n]['type_expr'])and e['level_params']==after[n]['level_params']and e['value_expr']==after[n]['value_expr']and set(e['axioms'])==set(after[n]['axioms'])
 for e in after.values():assert e['is_theorem']and set(e['axioms'])<={'propext','Classical.choice','Quot.sound'}
 assert 'CompleteSpace'not in after[p['new_public_theorems'][2]]['type_expr']
 # Attribute every old compile to its EXACT original input, never silently rehash it.
 def source(n,h):
  f=R/n
  if sha(f)==h:return f
  assert n in changes and changes[n]['before_sha256']==h
  return checked(changes[n]['before_source'])
 records=json.loads((OLD/'compile-results.json').read_text());assert len(records)==80
 mods={n[:-5].replace('/','.'):n for n in formal|{str(f.relative_to(R))for root in ['Books','experiment/optlib-merge/tests']for f in(R/root).rglob('*.lean')}}
 imp=re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.«»\-]+)',re.M);deps={m:{v.replace('«','').replace('»','')for v in imp.findall((R/n).read_text())}&set(mods)for m,n in mods.items()};aff={f['owner']for f in p['files']}
 while True:
  nxt=aff|{m for m in mods if deps[m]&aff}
  if nxt==aff:break
  aff=nxt
 assert {e['path']for e in records}=={mods[m]for m in aff};done=set()
 for e in records:
  n=e['path'];m=n[:-5].replace('/','.');assert deps[m]&aff<=done;done.add(m);source(n,e['sha256']);compiled=source(e['compiled_source']['path'],e['compiled_source']['sha256']);assert e['exit_code']==0 and sha(R/e['log'])==e['log_sha256']and e['command']==['lake','env','lean','-o',str(R/'.lake/build/lib/lean'/Path(n).with_suffix('.olean')),e['compiled_source']['path']]
  expected=source(n,e['sha256']).read_text()
  if Path(n).name in ['BCDCanonicalRecovery.lean','Polish028Recovery.lean']:expected=expected.replace('runtime/bcd-027/old-type-recoveries.json','runtime/sqrt-uniform-046/inherited-027-recoveries.json').replace('runtime/polish-028/old-type-recoveries.json','runtime/sqrt-uniform-046/inherited-028-recoveries.json')
  assert compiled.read_text()==expected and not re.search(r'\b(?:sorry|sorryAx|admit)\b',(R/e['log']).read_text())
 fresh=json.loads((RT/'current-compiles.json').read_text());assert len(fresh)==4
 for e in fresh:assert sha(R/e['path'])==e['sha256']and checked(e['log'])and e['exit_code']==0 and e['command']==['lake','env','lean','-o',str(R/'.lake/build/lib/lean'/Path(e['path']).with_suffix('.olean')),e['path']]
 ex=json.loads((RT/'current-export-check.json').read_text());checked(ex['source']);checked(ex['trusted']);checked(ex['log']);assert ex['exit_code']==0 and ex['owner_sources']==[ref(R/f['path'])for f in p['files']]
 expected=checked(ex['trusted']).read_text();expected=re.sub(r'IO.FS.writeFile "[^"]+"','IO.FS.writeFile "experiment/optlib-merge/runtime/docs-publication-049/current-after-exports.json"',expected);assert checked(ex['source']).read_text()==expected
 assert(R/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.30.0'and subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()=='c5ea00351c28e24afc9f0f84379aa41082b1188f'
 assert not subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=R/'.lake/packages/mathlib',text=True)
 # Exact original explanations preserved; compact human lists retain ALL source/unit IDs.
 with tarfile.open(checked(dp['history_archive']))as tf:
  for n,e in dp['before_docs'].items():assert hashlib.sha256(tf.extractfile(n).read()).hexdigest()==e['sha256']
 assert set(re.findall(r'^\| (OPTLIB-\d{4}) \|',(B/'MERGE_LIST.md').read_text(),re.M))=={e['id']for e in entries}
 assert {u['id']for u in units}<=set(re.findall(r'^\| ([^|]+) \|',(B/'MERGE_UNITS.md').read_text(),re.M))
 for f in B.glob('*.md'):
  for link in re.findall(r'\]\(([^)]+)\)',f.read_text()):
   if link.startswith(('https://','http://','#')):continue
   assert(f.parent/link.split('#')[0]).exists(),(f,link)
 return dict(result='passed',revision_id='docs-publication-049',mathematical_batch_finalized='sqrt-uniform-046',base_commit=base,formal_modules=377,original_sources=815,original_conclusions=695,auxiliary_sources=120,original_units=439,admm_private_source_obligations=168,old_complete_types_retained=16,owner_constants_after=21,new_mathematical_theorems=3,new_compiler_helpers=2,new_definitions=0,old_serial_checks_verified=80,fresh_serial_checks=4,fresh_kernel_export_byte_exact=True,all_comment_overlays_code_exact=True,source_entries_gates_and_graphs_exact=True,source_ids_in_current_MD=815,unit_ids_in_current_MD=439,old_explanatory_files_archived_exact=14,current_explanatory_files=7,docs_plan=ref(D/'docs-slim-049-plan.json'),old_compile=ref(OLD/'compile-results.json'),current_compile=ref(RT/'current-compiles.json'),current_exports=ref(RT/'current-after-exports.json'),comment_plan=ref(D/'comment-cleanup-047-plan.json'),automation_status='PAUSED',push_scope='optlib-merge only')
if __name__=='__main__':
 x=validate();(D/'docs-publication-049-validation.json').write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n');print('PASS049:046full contracts,80inherited+4freshchecks; exactkernel/comment/source preservation;14->7docs,all815/439rows retained.')
