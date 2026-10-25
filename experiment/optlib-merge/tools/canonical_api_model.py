"""Pure comparison rules for the explicit canonical API cleanup, not an admission waiver."""
import re,ast,copy
from pathlib import Path

def alpha_function(root):
 tree=ast.parse((root/'experiment/optlib-merge/tools/compare_transaction_expressions.py').read_text());fn=next(x for x in tree.body if isinstance(x,ast.FunctionDef)and x.name=='erase_binder_names');ns={'re':re};exec(compile(ast.Module(body=[fn],type_ignores=[]),'<original binder alpha equivalence>','exec'),ns);return ns['erase_binder_names']

def compare(root,plan,before,after,old_aux,new_aux,auxiliary_map):
 assert len(before)==847 and len(after)==840 and len(old_aux)==len(new_aux)==12
 mapping={**plan['symbol_renames'],**auxiliary_map};old=before+old_aux;new={e['name']:e for e in after+new_aux};assert len(old)==859 and len(new)==852
 assert len({e['name']for e in old})==len(old) and len({e['name']for e in after})==len(after)
 assert not set(auxiliary_map)&{e['name']for e in before}
 fibers={}
 for e in before:fibers.setdefault(plan['symbol_renames'].get(e['name'],e['name']),[]).append(e['name'])
 folds={n:members for n,members in fibers.items()if len(members)>1}
 assert set(folds)==set(plan['coalesced_aliases']) and all(len(m)==2 and n in m for n,m in folds.items())
 assert {mapping.get(e['name'],e['name'])for e in old}==set(new)
 assert all(n not in new for n in mapping)
 alpha=alpha_function(root);pattern=re.compile(r'(Lean\.Expr\.(?:const|proj)\s+)`('+'|'.join(map(re.escape,sorted(mapping,key=len,reverse=True)))+r')(?![A-Za-z0-9_.])');exact=[];kernel=[]
 for e in old:
  a=new[mapping.get(e['name'],e['name'])];assert set(e['axioms'])==set(a['axioms'])<= {'propext','Classical.choice','Quot.sound'}
  for field in ['type_expr','value_expr']:
   if e[field]is None:assert a[field]is None;continue
   assert a[field]is not None
   translated=pattern.sub(lambda m:m[1]+'`'+mapping[m[2]],e[field]);ob=e['name']+':'+field
   (exact if alpha(translated)==alpha(a[field])else kernel).append(ob)
 return exact,kernel

def canonical_target(target,plan):
 result=copy.deepcopy(target);result['declarations']=[plan['symbol_renames'].get(n,n)for n in target.get('declarations',[])];files=[]
 for path in target.get('files',[]):files.extend([m.replace('.','/')+'.lean'for m in plan['module_map'].get(path[:-5].replace('/','.'),[])]or[path])
 result['files']=list(dict.fromkeys(files));result['historical_anchor_commit']=result.pop('commit',None);result['owner_revision']='architecture-023';return result
