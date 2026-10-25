"""Additional mandatory full-owner audit for owners extended across transactions.
Existing owner/statistics verifiers remain unchanged. Run this before rendering.
"""
from pathlib import Path
import argparse,json,hashlib,re,sys,subprocess,datetime,contextlib,io
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs';sys.path.insert(0,str(B/'tools'));from owner_revisions import validated_revision,assert_historical_owner
p=argparse.ArgumentParser();p.add_argument('--render',action='store_true');a=p.parse_args();sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();ref=lambda f:dict(path=str(f.relative_to(R)),sha256=sha(f));assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
ctx=validated_revision(R);e=json.loads((D/'merge-effects.json').read_text());cfg=e['expanded_owner_catalog'];assert cfg['auditor']==ref(Path(__file__));u={x['id']:x for x in json.loads((D/'integration-units.json').read_text())['units']};exports_ref=ctx[2]['expression_inputs']['after'];assert ref(R/exports_ref['path'])==exports_ref;exports=json.loads((R/exports_ref['path']).read_text());targets={t['declaration']:t for z in e['batches']for t in z['targets']};results=[]
for spec in cfg['modules']:
 owner=spec['file'];f=R/owner;assert sha(f)==spec['source_sha256'];wanted={n for n,t in targets.items()if t['file']==owner and t['origin']=='new_public'};assert wanted==set(spec['expected_public_theorems']);text=f.read_text()
 if spec['complete_set_method']=='source_theorem_declarations':actual=re.findall(r'^theorem\s+([^\s(]+)',text,re.M)
 else:
  assert spec['complete_set_method']=='actual_full_owner_export';actual=[x['name']for x in exports if x['owner'].replace('.','/')+'.lean'==owner];assert all(x['value_expr']is None for x in exports if x['name']in actual),'Unexpected non-theorem public owner member'
 assert len(actual)==len(set(actual))and set(actual)==wanted,(owner,actual,sorted(wanted));checks=[]
 for z in e['batches']:
  for t in z['targets']:
   if t['file']==owner and t['origin']=='new_public':
    commit=u[z['unit_id']]['target']['commit'];assert_historical_owner(R,owner,commit,text,declarations=[t['declaration']],context=ctx);checks.append(dict(declaration=t['declaration'],unit_id=z['unit_id'],implementation_commit=commit,result='passed'))
 assert set(x['declaration']for x in checks)==wanted;results.append(dict(file=owner,source_sha256=sha(f),complete_public_theorems=sorted(wanted),complete_set_method=spec['complete_set_method'],actual_declaration_anchor_checks=checks,result='passed'))
rt=B/'runtime/expanded-owner-audits'/ctx[0]['revision_id']/datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ');rt.mkdir(parents=True,exist_ok=False);log=rt/'audit.log';log.write_text('\n'.join('PASS '+x['file']+' '+str(len(x['actual_declaration_anchor_checks']))+' actual anchors'for x in results)+'\n');report=dict(result='passed',revision_id=ctx[0]['revision_id'],checked_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),command=['python3','-B',str(Path(__file__).relative_to(R))]+sys.argv[1:],auditor=ref(Path(__file__)),catalog=ref(D/'merge-effects.json'),unit_catalog=ref(D/'integration-units.json'),registry=ref(D/'owner-revisions.json'),strict_validation=ctx[0]['validation'],strict_candidate=ctx[0]['candidate'],actual_owner_export=exports_ref,log=ref(log),modules=results);(rt/'audit.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n');print('PASS mandatory expanded-owner audit',len(results),'modules',sum(len(x['actual_declaration_anchor_checks'])for x in results),'actual anchors',flush=True)
if a.render:subprocess.run(['python3','-B','experiment/optlib-merge/tools/merge_list.py'],cwd=R,check=True)
