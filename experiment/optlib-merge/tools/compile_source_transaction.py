#!/usr/bin/env python3
"""Serial new-source proofs over an unchanged, accepted public-library baseline.

Old proof records retain their original context and are never relabelled as fresh.
Only a frozen new-source DAG is compiled. No acceptance or ledger promotion occurs.
"""
from pathlib import Path
import argparse,json,hashlib,subprocess,re,time,fcntl
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--plan',required=True);p.add_argument('--runtime',required=True);a=p.parse_args()
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';P=R/a.plan
assert re.fullmatch(r'[a-z0-9-]+',a.runtime)
RT=B/'runtime'/a.runtime
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def ref(p):return {'path':str(p.relative_to(R)),'sha256':sha(p)}
def write(p,x):p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
plan=json.loads(P.read_text());prior_ref=plan['prior_validation'];assert ref(R/prior_ref['path'])==prior_ref
prior=json.loads((R/prior_ref['path']).read_text());registry=json.loads((B/'docs/owner-revisions.json').read_text());parent=registry['revisions'][-1]
canonical=lambda x:hashlib.sha256(json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()).hexdigest()
assert parent['status']=='accepted'
assert parent['validation']==prior_ref and plan['parent_revision']=={'revision_id':parent['revision_id'],'sha256':canonical(parent)}
assert plan['public_new']=={} and plan['public_new_definitions']=={} and plan['kind']=='source_only_canonical_integration'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()==plan['base_commit'], 'Compile new source before committing the candidate; exact base required'
assert 'version 4.30.0' in subprocess.check_output(['lake','env','lean','--version'],cwd=R,text=True)
for pkg in json.loads((R/'lake-manifest.json').read_text())['packages']:
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages'/pkg['name'],text=True).strip()==pkg['rev']
old_context_ref=prior['consumer_context'];assert ref(R/old_context_ref['path'])==old_context_ref
old_context=json.loads((R/old_context_ref['path']).read_text());old_context_sha=old_context.pop('sha256');assert hashlib.sha256(json.dumps(old_context,sort_keys=True).encode()).hexdigest()==old_context_sha
old_sources=prior['current_lean_files'];new_sources={x['path']:x['sha256'] for x in plan['new_lean_files']}
assert len(new_sources)==len(plan['new_lean_files']) and not(set(new_sources)&set(old_sources))
assert all(path.startswith('experiment/optlib-merge/tests/') and path.endswith('.lean') for path in new_sources), 'Source-only scope excludes new public/Books modules'
assert all(path.startswith(str(RT.relative_to(R))+'/') and path.endswith('.lean') and path not in old_sources for path in plan['generated_audit_sources'])
expected=old_sources|new_sources

def inventory():
 return {str(p.relative_to(R)):sha(p) for base in ['ReasLib','Books','experiment/optlib-merge/tests'] for p in (R/base).rglob('*.lean')}|{'ReasLib.lean':sha(R/'ReasLib.lean')}
def verify_baseline():
 assert inventory()==expected,'Unplanned Lean change or old-source mutation'
 for path,h in old_context['inputs'].items():assert sha(R/path)==h,path
 for record in prior['checked_records']:
  assert record['exit_code']==0 and sha(R/record['path'])==record['sha256'] and sha(R/record['log'])==record['log_sha256'],record['path']
verify_baseline()
# Reject every accepted evidence prefix before writing a new log.
for rev in registry['revisions']:
 v=json.loads((R/rev['validation']['path']).read_text())
 refs=v['checked_records']+v['expression_export_artifacts']+[v['consumer_context']]+v['immutable_historical_artifacts']
 assert not any(x.get('path','').startswith(str(RT.relative_to(R))+'/') or x.get('log','').startswith(str(RT.relative_to(R))+'/') for x in refs)
RT.mkdir(exist_ok=True);(RT/'compile').mkdir(exist_ok=True)
# The preceding verifier/source-export queue uses the same task-wide serialization lock.
lock=(B/'runtime/indicator/verifier.lock').open('r+')
try:fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
except BlockingIOError:raise SystemExit('Existing serial Lean executor is active')
modules={path[:-5].replace('/','.'):path for path in expected}
for path in expected:
 if path.startswith('Books/'):modules[path[6:-5].replace('/','.')]=path
external={}
for path in old_context['inputs']:
 if path.startswith('.lake/packages/') and path.endswith('.lean'):
  external['/'.join(path.split('/')[3:])[:-5].replace('/','.')]=path
verified_old={x['path'] for x in prior['checked_records']}
from proof_imports import imports
sources=dict(new_sources);sources.update(plan['generated_audit_sources'])
dag={};ordered=[];seen=set();active=set()
for path,h in sources.items():
 assert sha(R/path)==h
 assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom)\b',(R/path).read_text()),path
 deps=[]
 for mod in imports((R/path).read_text()):
  if mod in modules:
   target=modules[mod]
   assert target in sources or target in verified_old,(path,target,'unverified baseline import')
   deps.append(target)
  else:assert mod in external,(path,mod,'unknown import')
 dag[path]=deps

def visit(path):
 if path in seen:return
 assert path not in active,'Cycle in new proof DAG';active.add(path)
 for dep in dag[path]:
  if dep in sources:visit(dep)
 active.remove(path);seen.add(path);ordered.append(path)
for path in sources:visit(path)
manifest={'schema_version':1,'kind':'source_only_new_proof_dag','revision_id':plan['revision_id'],'plan':ref(P),'baseline_validation':prior_ref,'baseline_consumer_context':old_context_ref,'compiler':ref(Path(__file__).resolve()),'import_parser':ref(Path(__file__).with_name('proof_imports.py').resolve()),'inputs':{**sources,**{str(p.relative_to(R)):sha(p) for p in [P,Path(__file__).resolve(),Path(__file__).with_name('proof_imports.py').resolve(),R/prior_ref['path'],R/old_context_ref['path'],R/'lean-toolchain',R/'lake-manifest.json']}},'new_current_lean_files':new_sources,'import_dag':dag,'compile_order':ordered,'baseline_source_inventory_sha256':canonical(old_sources),'baseline_unchanged':True,'old_modules_import_new_nodes':False}
manifest_path=RT/'proof-source-manifest.json';write(manifest_path,manifest);mh=sha(manifest_path);records=[]
for path in ordered:
 dest=R/'.lake/build/lib/lean'/Path(path).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
 log=RT/'compile'/(path.replace('/','_')+'.log');cmd=['lake','env','lean','-DrelaxedAutoImplicit=false','-o',str(dest.relative_to(R)),path];start=time.monotonic()
 with log.open('w') as stream:code=subprocess.call(cmd,cwd=R,stdout=stream,stderr=subprocess.STDOUT)
 record={'path':path,'sha256':sha(R/path),'command':cmd,'exit_code':code,'seconds':round(time.monotonic()-start,3),'log':str(log.relative_to(R)),'log_sha256':sha(log),'kind':'source_certificate' if path!=plan['smoke'] else 'architecture_smoke','proof_source_manifest_sha256':mh,'evidence':'fresh_serial_compile'}
 print(path,code,flush=True)
 if code:print(log.read_text(),flush=True);raise SystemExit(code)
 records.append(record);write(RT/'new-proof-partial.json',records)
verify_baseline()
for path,h in manifest['inputs'].items():assert sha(R/path)==h,path
write(RT/'new-proof-results.json',records);print('PASS',len(records),'new sources; all old source/log/context bytes unchanged; no old Books recompiled',flush=True)
