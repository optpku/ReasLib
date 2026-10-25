"""Additional complete-owner audit for later public refinements.

Keep original validators unchanged. Check the actual full exported theorem set,
then each historical or later declaration at its actual accepted implementation.
"""
from pathlib import Path
import json,hashlib,sys,datetime,subprocess,re
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs'
sys.path.insert(0,str(B/'tools'))
from owner_revisions import validated_revision,assert_historical_owner
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
ref=lambda f:dict(path=str(f.relative_to(R)),sha256=sha(f))
assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
ctx=validated_revision(R);catalog=json.loads((D/'merge-effects.json').read_text());cfg=catalog['public_refinement_owner_catalog']
assert cfg['auditor']==ref(Path(__file__))
export_ref=ctx[2]['expression_inputs']['after'];assert ref(R/export_ref['path'])==export_ref
exports=json.loads((R/export_ref['path']).read_text());results=[]
units={x['id']:x for x in json.loads((D/'integration-units.json').read_text())['units']}
registry=json.loads((D/'owner-revisions.json').read_text())
for spec in cfg['modules']:
 f=R/spec['file'];assert sha(f)==spec['source_sha256']
 actual={x['name']:x for x in exports if x['owner'].replace('.','/')+'.lean'==spec['file']}
 assert len(actual)==len(spec['expected_public_theorems']) and set(actual)==set(spec['expected_public_theorems'])
 assert all(x['value_expr'] is None for x in actual.values()),'Unexpected exported data member'
 anchors=spec['declaration_anchors'];assert set(anchors)==set(actual)
 raw_names=re.findall(r'^theorem\s+([^\s(]+)',f.read_text(),re.M)
 assert len(raw_names)==len(set(raw_names)) and set(raw_names)==set(actual)
 # Re-derive every anchor independently from preserved source units or an
 # actually accepted refinement, rather than trusting caller-supplied commits.
 mf_ref=spec['refinement_manifest'];assert ref(R/mf_ref['path'])==mf_ref
 matches=[r for r in registry['revisions']if json.loads((R/r['plan']['path']).read_text()).get('public_refinement_manifest')==mf_ref]
 assert len(matches)==1 and matches[0]['status']=='accepted'
 refined=matches[0];mf=json.loads((R/mf_ref['path']).read_text());candidate=json.loads((R/refined['candidate']['path']).read_text())
 accepted_owners={x['declaration']:x for x in candidate['declaration_owners']}
 derived={name:set()for name in actual}
 for batch in catalog['batches']:
  for target in batch['targets']:
   if target['file']==spec['file'] and target['declaration'] in actual:
    derived[target['declaration']].add(units[batch['unit_id']]['target']['commit'])
 for binding in mf['bindings']:
  for name in binding['public_targets']:
   if name in actual:
    assert name in mf['new_public_declarations'] and accepted_owners[name]['old_file'] is None
    assert accepted_owners[name]['new_file']==spec['file']
    derived[name].add(refined['implementation_commit'])
 assert {n:sorted(a)for n,a in derived.items()}==anchors

 checks=[]
 for name in sorted(actual):
  assert set(actual[name]['axioms'])<={'propext','Classical.choice','Quot.sound'}
  assert anchors[name] and len(anchors[name])==len(set(anchors[name]))
  for commit in anchors[name]:
   assert_historical_owner(R,spec['file'],commit,f.read_text(),declarations=[name],context=ctx)
   checks.append(dict(declaration=name,implementation_commit=commit,result='passed'))
 results.append(dict(file=spec['file'],source_sha256=sha(f),complete_public_theorems=sorted(actual),actual_declaration_anchor_checks=checks,result='passed'))
rt=B/'runtime/refinement-owner-audits'/ctx[0]['revision_id']/datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ');rt.mkdir(parents=True,exist_ok=False)
log=rt/'audit.log';log.write_text('\n'.join('PASS '+x['file']+' '+str(len(x['actual_declaration_anchor_checks']))+' actual declaration anchors'for x in results)+'\n')
x=dict(result='passed',revision_id=ctx[0]['revision_id'],checked_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),auditor=ref(Path(__file__)),catalog=ref(D/'merge-effects.json'),registry=ref(D/'owner-revisions.json'),strict_validation=ctx[0]['validation'],strict_candidate=ctx[0]['candidate'],actual_owner_export=export_ref,log=ref(log),modules=results)
(rt/'audit.json').write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
print('PASS additional complete refinement-owner audit',len(results),'modules',sum(len(x['actual_declaration_anchor_checks'])for x in results),'actual declaration anchors',flush=True)
