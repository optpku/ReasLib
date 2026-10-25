#!/usr/bin/env python3
"""Record completed technical checks without approving independent source contracts."""
from pathlib import Path
import json,subprocess,sys
ROOT=Path(__file__).resolve().parents[3]
BASE=ROOT/'experiment/optlib-merge'
def record(stem):
    assert subprocess.check_output(['git','branch','--show-current'],cwd=ROOT,text=True).strip()=='optlib-merge'
    load=lambda p:json.loads(p.read_text())
    def save(p,x):p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
    plan=load(BASE/f'docs/batches/{stem}-plan.json');v=load(BASE/f'runtime/{stem}-results.json')
    assert v['implementation_commit']==subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    for key,val in plan['validation']['expected'].items():assert v[key]==val
    (BASE/f'docs/batches/{stem}-validation.json').write_bytes((BASE/f'runtime/{stem}-results.json').read_bytes());ev=f'experiment/optlib-merge/docs/batches/{stem}-validation.json'
    ledger=load(BASE/'docs/merge-list.json');units=load(BASE/'docs/integration-units.json');effects=load(BASE/'docs/merge-effects.json');rows={x['id']:x for x in ledger['entries']};uids=set()
    for m in plan['mapping']:
        x=rows[m['source_id']];assert x['status']=='designing'
        ts=m.get('targets',[{'file':m['target_file'],'declaration':m['target_name']}])
        x.update(status='verifying',decision=m.get('decision','promote_or_abstract' if any(t['file'] in plan['public_new'] for t in ts) else 'reuse_existing'),target={'files':list(dict.fromkeys(t['file'] for t in ts)),'declarations':[t['declaration'] for t in ts],'commit':v['implementation_commit']})
        uids.update(x['decomposition']['unit_ids'])
        for gate in ('proof','source_recovery','regression','axiom_audit'):x['verification'][gate]={'status':'passed','evidence':[ev]}
        x['verification']['source_contract']['evidence']=[ev,plan['validation']['original_contract']]
        x['notes']=x['decomposition']['rationale']+' 完整恢复、消费者及公理审计通过，待独立合同最终确认。'
    for unit in units['units']:
        if unit['id'] not in uids:continue
        assert unit['status']=='frozen';unit['status']='verifying';unit['target']['commit']=v['implementation_commit']
        for gate in ('compile','proof','regression','axiom_audit'):unit['verification'][gate]={'status':'passed','evidence':[ev]}
    for annotation in plan.get('effect_annotations',[]):
        assert annotation['unit_id'] not in {a['unit_id'] for a in effects['batches']};effects['batches'].append(annotation)
    for annotation in plan.get('definition_annotations',[]):effects.setdefault('data_batches',[]).append(annotation)
    effects.setdefault('cross_batch_group_notes',{}).update(plan.get('cross_batch_group_notes',{}))
    for file in plan['public_new']:
        assert file not in effects['complete_new_owner_modules'];effects['complete_new_owner_modules'].append(file)
    for path,data in [('merge-list.json',ledger),('integration-units.json',units),('merge-effects.json',effects)]:save(BASE/'docs'/path,data)
    print('Recorded technical gates; independent source-contract review remains pending.',flush=True)
if __name__=='__main__':record(sys.argv[1])
