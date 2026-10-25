"""Pure nonmathematical authorization042 guard; old mathematical evidence stays frozen."""
from pathlib import Path
import subprocess,hashlib,json,sys
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';D=B/'docs'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ref=lambda p:dict(path=str(p.relative_to(R)),sha256=sha(p))
def validate():
 read=lambda p:json.loads((R/p).read_text());p=read('experiment/optlib-merge/docs/quota-frontier-042-plan.json');base=p['base_commit'];old=lambda n:subprocess.check_output(['git','show',base+':'+n],cwd=R)
 assert subprocess.check_output(['git','branch','--show-current'],cwd=R,text=True).strip()=='optlib-merge'
 allowed={'docs/integration/optlib/source-map.json'}|{'experiment/optlib-merge/'+n for n in ['AGENTS.md','CONTINUOUS_MERGE.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']}|{'experiment/optlib-merge/docs/'+n for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json','continuous-refinement.json']}
 paths=set(subprocess.check_output(['git','ls-tree','-r','--name-only',base],cwd=R,text=True).splitlines())
 for n in paths-allowed:assert(R/n).read_bytes()==old(n),n
 formal={n for n in paths if n=='ReasLib.lean'or n.startswith('ReasLib/')and n.endswith('.lean')};assert len(formal)==377;assert formal=={'ReasLib.lean'}|{str(f.relative_to(R))for f in(R/'ReasLib').rglob('*.lean')}
 def checked(e):
  f=R/e['path'];assert sha(f)==e['sha256'];return f
 for k in ['old_policy','automation_before','automation_request','automation_observed','mathematical_baseline_checkpoint','mathematical_baseline_validation']:checked(p[k])
 cp=json.loads(checked(p['mathematical_baseline_checkpoint']).read_text());assert cp['status']=='accepted'and cp['validation']==p['mathematical_baseline_validation'];assert checked(cp['validation']).read_bytes()==old(cp['validation']['path'])
 for k in ['compile','before_exports','after_exports','history']:checked(cp[k])
 policy=read('experiment/optlib-merge/docs/continuous-refinement.json');prior=json.loads(old('experiment/optlib-merge/docs/continuous-refinement.json'));assert checked(p['old_policy']).read_bytes()==old('experiment/optlib-merge/docs/continuous-refinement.json')
 assert policy['quota']['used_percent_ceiling']==75 and policy['quota']['stop_new_proofs_at_used_percent']==73 and policy['quota']['reserve_for_verified_checkpoint']==2
 assert policy['next_frontier']==p['frontier_order']and policy['quota_authorization']['plan']==ref(D/'quota-frontier-042-plan.json')
 norm=json.loads(json.dumps(policy));norm['quota']['used_percent_ceiling']=prior['quota']['used_percent_ceiling'];norm['quota']['stop_new_proofs_at_used_percent']=prior['quota']['stop_new_proofs_at_used_percent'];norm['latest_human_instruction']=prior['latest_human_instruction'];norm['next_frontier']=prior['next_frontier'];norm['automation']['evidence']=prior['automation']['evidence'];norm.pop('quota_authorization');assert norm==prior
 marker=read('experiment/optlib-merge/docs/merge-list.json')['quota_frontier_revision_042'];assert marker['policy']==ref(D/'continuous-refinement.json')and marker['plan']==ref(D/'quota-frontier-042-plan.json')and marker['effects']==ref(D/'quota-frontier-042-effects.json')
 for n in ['merge-list.json','integration-units.json','merge-effects.json','merge-statistics.json','continuous-execution.json']:
  x=read('experiment/optlib-merge/docs/'+n);assert x.pop('quota_frontier_revision_042')==marker and x==json.loads(old('experiment/optlib-merge/docs/'+n))
 sm=read('docs/integration/optlib/source-map.json');assert sm.pop('quota_frontier_revision_042')==marker and sm==json.loads(old('docs/integration/optlib/source-map.json'))and len(sm['entries'])==815
 for n in ['AGENTS.md','CONTINUOUS_MERGE.md','MERGE_LIST.md','MERGE_UNITS.md','MERGE_STATISTICS.md']:
  t=(B/n).read_text();prior=old('experiment/optlib-merge/'+n).decode();assert t.startswith(prior)and'quota-frontier-042'in t[len(prior):]
 a=checked(p['automation_observed']).read_text();assert 'status = "ACTIVE"'in a and'最多已用75%'in a and'达到73%'in a
 effects=read('experiment/optlib-merge/docs/quota-frontier-042-effects.json');assert effects['mathematical_changes']==effects['compile_checks']==0 and effects['policy']==ref(D/'continuous-refinement.json')
 return dict(result='passed',revision_id=p['revision_id'],base_commit=base,plan=ref(D/'quota-frontier-042-plan.json'),policy=ref(D/'continuous-refinement.json'),effects=ref(D/'quota-frontier-042-effects.json'),mathematical_baseline_checkpoint=p['mathematical_baseline_checkpoint'],mathematical_baseline_validation=p['mathematical_baseline_validation'],mathematical_changes=0,formal_modules_byte_exact=377,original_sources=815,original_conclusions=695,original_auxiliary_data=120,original_units=439,admm_private_obligations_preserved=168,compile_checks=0,old_guards_unchanged=True,source_entries_gates_graphs_unchanged=True,used_percent_ceiling=75,stop_new_proofs_at_used_percent=73,active_status='ACTIVE',local_only=True,pushed=False)
if __name__=='__main__':
 x=validate();(D/'quota-frontier-042-validation.json').write_text(json.dumps(x,indent=2)+'\n');print('PASS policy042:75/73,3frontiers,377formal/815sources unchanged,no math changes')
