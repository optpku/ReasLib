#!/usr/bin/env python3
"""Validate completed transaction evidence; no state promotion or Lean invocation.

Every new merge batch must create an explicit next transaction. check_batch.py
is historical tooling and cannot select a current owner-revision baseline.
"""
from pathlib import Path
import argparse,json,hashlib,re,subprocess
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--plan',required=True);p.add_argument('--runtime',required=True);a=p.parse_args()
r=Path(__file__).resolve().parents[3];b=r/'experiment/optlib-merge';rt=b/'runtime'/a.runtime
assert subprocess.check_output(['git','branch','--show-current'],cwd=r,text=True).strip()=='optlib-merge'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
plan=json.loads((r/a.plan).read_text());prior=json.loads((r/plan['prior_validation']['path']).read_text())
assert sha(r/plan['prior_validation']['path'])==plan['prior_validation']['sha256']
context=json.loads((rt/'consumer-run-context.json').read_text());h=context.pop('sha256');assert hashlib.sha256(json.dumps(context,sort_keys=True).encode()).hexdigest()==h
for path,expected in context['inputs'].items():assert sha(r/path)==expected,path
core_context=json.loads((rt/'core-context.json').read_text());ch=core_context.pop('sha256');assert hashlib.sha256(json.dumps(core_context,sort_keys=True).encode()).hexdigest()==ch
for path,expected in core_context['inputs'].items():assert sha(r/path)==expected,path
core=json.loads((rt/'core-results.json').read_text());cons=json.loads((rt/'consumer-results.json').read_text())
expected={str(p.relative_to(r)) for p in (r/'ReasLib').rglob('*.lean')}|{'ReasLib.lean'}
assert {x['path'] for x in core}==expected
for x in core+cons:
 assert x['exit_code']==0 and sha(r/x['path'])==x['sha256'] and sha(r/x['log'])==x['log_sha256'],x['path']
 if x in cons:assert x['run_context_sha256']==h
 elif x['architecture_evidence']=='fresh_serial_compile':assert x['core_context_sha256']==ch
for row in plan['file_changes']:
 path=r/row['path'];assert (sha(path) if path.exists() else None)==row['candidate_sha256'],row['path']
# Parse complete types/axioms from the actual Lean output, with no pp elisions.
audit=next(x for x in cons if x['path']==str((rt/'finite-convex-full-audit.lean').relative_to(r)))
output=(r/audit['log']).read_text();assert '⋯' not in output
names=json.loads((rt/'audit-names.json').read_text());contracts=[];position=0
for n in names:
 match=re.search(re.escape("'"+n+"'")+r' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)',output[position:]);assert match,n
 axioms=[re.sub(r'\.\{[^}]*\}','',x.strip()) for x in (match[1] or '').split(',') if x.strip()]
 assert set(axioms)<={'propext','Classical.choice','Quot.sound'},(n,axioms)
 contracts.append({'declaration':n,'type_display':output[position:position+match.start()].strip(),'axioms':axioms});position+=match.end()
assert len(contracts)==13
(rt/'finite-convex-contracts-and-axioms.json').write_text(json.dumps(contracts,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'result':'passed','revision':plan['revision_id'],'core':len(core),'fresh_core':sum(x['architecture_evidence']=='fresh_serial_compile' for x in core),'consumers':len(cons),'new_fulltype_axiom_audits':len(contracts),'source_ids':plan['selected_source_ids']},ensure_ascii=False))
