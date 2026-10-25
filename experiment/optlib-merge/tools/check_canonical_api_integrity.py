from pathlib import Path
import sys,json,copy
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';RT=B/'runtime/canonical-023';sys.path.insert(0,str(B/'tools'));from canonical_api_model import compare
p=json.loads((B/'docs/architecture-023-plan.json').read_text());before=json.loads((RT/'before-full-expressions.json').read_text());after=json.loads((RT/'after-full-expressions.json').read_text());oa=json.loads((RT/'before-generated-auxiliaries.json').read_text());na=json.loads((RT/'after-generated-auxiliaries.json').read_text());aux=json.loads((RT/'generated-auxiliary-map.json').read_text())['map'];cases=[]
def reject(label,pp=p,bb=before,aa=after,mm=aux):
 try:compare(R,pp,bb,aa,oa,na,mm)
 except (AssertionError,KeyError):cases.append(label);return
 raise AssertionError('Accepted corrupted transaction: '+label)
reject('missing_public_conclusion_rejected',aa=after[:-1]);reject('unexpected_public_addition_rejected',aa=after+[after[0]]);bad=copy.deepcopy(p);bad['coalesced_aliases']=bad['coalesced_aliases'][:-1];reject('unapproved_coalescence_rejected',pp=bad);bad=copy.deepcopy(p);bad['symbol_renames']['euclideanSubdifferential']='subdifferential';reject('wrong_canonical_target_rejected',pp=bad);bad=list(after);bad[0]={**bad[0],'axioms':bad[0]['axioms']+['sorryAx']};reject('new_axiom_rejected',aa=bad);bad=list(after);bad[0]={**bad[0],'name':after[1]['name']};reject('duplicate_public_identity_rejected',aa=bad)
x=dict(result='passed',cases=cases,scope='Pure audit-boundary mutation tests using actual final before/after exports; no Lean reexecution.');(RT/'model-negative.json').write_text(json.dumps(x,indent=2)+'\n');print(x)
