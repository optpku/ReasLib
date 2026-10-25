"""Read-only acceptance check for the local architecture revision and its source ledger."""
from pathlib import Path
from collections import Counter
import json,subprocess
import merge_list
from owner_revisions import validated_revision,check_current

def main():
 root=Path(__file__).resolve().parents[3]
 assert subprocess.check_output(['git','branch','--show-current'],cwd=root,text=True).strip()=='optlib-merge'
 context=validated_revision(root);assert context is not None
 revision,_,validation=context;b=root/'experiment/optlib-merge'
 ledger=json.loads((b/'docs/merge-list.json').read_text());units=json.loads((b/'docs/integration-units.json').read_text());inventory=json.loads((b/'docs/source-inventory.json').read_text())
 merge_list.validate(ledger,inventory);merge_list.validate_units(units,ledger)
 selected=set(json.loads((root/revision['plan']['path']).read_text()).get('selected_source_ids',[]))
 before=json.loads(subprocess.check_output(['git','show',revision['base_commit']+':experiment/optlib-merge/docs/merge-list.json'],cwd=root,text=True));old={x['id']:x for x in before['entries']}
 assert len(ledger['entries'])==815 and set(old)=={x['id'] for x in ledger['entries']}
 for x in ledger['entries']:
  y=old[x['id']]
  assert x['source_identity']==y['source_identity'] and x['source']==y['source'],x['id']
  if x['id'] in selected:
   assert y['status']!='merged' and x['status']=='merged'
   continue
  assert x['status']==y['status'] and x['target']['commit']==y['target']['commit'] and x['target']['declarations']==y['target']['declarations'],x['id']
  for gate,record in y['verification'].items():assert record['status']==x['verification'][gate]['status'] and set(record['evidence'])<=set(x['verification'][gate]['evidence'])
 before_units=json.loads(subprocess.check_output(['git','show',revision['base_commit']+':experiment/optlib-merge/docs/integration-units.json'],cwd=root,text=True));old_units={x['id']:x for x in before_units['units']}
 assert set(old_units)<={x['id'] for x in units['units']},'Old integration unit ID lost'
 for x in units['units']:
  if x['id'] not in old_units:
   assert set(x['source_ids'])<=selected and x['status']=='accepted';continue
  y=old_units[x['id']]
  for key in ['source_ids','status','statement_dependencies','proof_dependencies']:assert x[key]==y[key],(x['id'],key)
 for p in (root/'ReasLib').rglob('*.lean'):
  text=p.read_text();assert 'import ReasLib.Analysis.Optimization' not in text
  if p.is_relative_to(root/'ReasLib/LinearAlgebra/Matrix'):assert 'import ReasLib.Analysis.' not in text
 old_frob=subprocess.check_output(['git','show',revision['base_commit']+':ReasLib/Analysis/Matrix/Frobenius.lean'],cwd=root,text=True);new_frob=(root/'ReasLib/Analysis/Matrix/Frobenius.lean').read_text();marker='namespace Norms.Frobenius';end='end Norms.Frobenius'
 assert old_frob.split(marker)[1].split(end)[0]==new_frob.split(marker)[1].split(end)[0]
 check_current(root,context)
 print(json.dumps({'result':'passed','revision':revision['revision_id'],'sources':len(ledger['entries']),'accepted':sum(x['status']=='merged' for x in ledger['entries']),'core_root_records':len(validation['core']),'source_certificates':len(validation['certificate_checks']),'kernel_defeq_obligations':len(validation['expression_comparison']['kernel_defeq_obligations']),'types':validation['expression_comparison']['records_after'],'data_bodies':validation['expression_comparison']['data_bodies'],'new_sources':len(selected),'verified_revision_chain':len(context.chain)},ensure_ascii=False))
if __name__=='__main__':main()
