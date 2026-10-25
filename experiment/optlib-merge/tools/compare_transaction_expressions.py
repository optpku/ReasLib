from pathlib import Path
import json,hashlib,re
import argparse
parser=argparse.ArgumentParser(description='Compare exact exported Lean expressions for a frozen transaction.')
parser.add_argument('--plan',required=True);parser.add_argument('--runtime',required=True)
args=parser.parse_args();r=Path(__file__).resolve().parents[3];rt=r/'experiment/optlib-merge/runtime'/args.runtime
p=json.loads((r/args.plan).read_text());before=json.loads((rt/'before-full-expressions.json').read_text());after=json.loads((rt/'after-full-expressions.json').read_text());old={x['name']:x for x in before};new={x['name']:x for x in after};assert len(old)==len(before);assert len(new)==len(after)
allowed=set(p.get('new_public_declarations',[]))
normalizations={} # No blanket constant-name normalization; the one private proof relocation is kernel-audited.
def erase_binder_names(s):
 # Lean forall/lam/let binder names are alpha-renaming hints; bvar indices and binderInfo remain exact.
 pattern=re.compile(r'Lean\.Expr\.(?:forallE|lam|letE)\s+')
 pieces=[];last=0
 for m in pattern.finditer(s):
  start=m.end();end=start
  if s[start]=='(':
   depth=0;quoted=False;escaped=False
   while end<len(s):
    ch=s[end]
    if quoted:
     if escaped:escaped=False
     elif ch=='\\':escaped=True
     elif ch=='"':quoted=False
    elif ch=='"':quoted=True
    elif ch=='(':depth+=1
    elif ch==')':
     depth-=1
     if depth==0:end+=1;break
    end+=1
  else:
   guillemet=False
   while end<len(s):
    ch=s[end]
    if ch=='«':guillemet=True
    if ch=='»':guillemet=False
    if ch.isspace() and not guillemet:break
    end+=1
  pieces.extend([s[last:start],'Lean.Name.anonymous']);last=end
 pieces.append(s[last:]);return ''.join(pieces)
def norm(s):
 if s is None:return None
 for a,b in normalizations.items():s=s.replace(a,b)
 return erase_binder_names(s)
missing=sorted(set(old)-set(new));added=sorted(set(new)-set(old));diff=[]
for name in sorted(set(old)&set(new)):
 for k in ['type_expr','value_expr']:
  a=norm(old[name][k]);b=norm(new[name][k])
  if a!=b:
   x=next((i for i,(u,v) in enumerate(zip(a or '',b or '')) if u!=v),0);diff.append({'name':name,'field':k,'old_excerpt':(a or '')[max(x-100,0):x+220],'new_excerpt':(b or '')[max(x-100,0):x+220]})
 assert set(new[name]['axioms'])<={'propext','Classical.choice','Quot.sound'},name
 assert set(new[name]['axioms'])==set(old[name]['axioms']),name
out={'missing':missing,'added':added,'differences':diff,'records_before':len(before),'records_after':len(after),'data_bodies':sum(x['value_expr'] is not None for x in before),'all_types_and_data_identical':not(missing or diff) and set(added)==allowed,'binder_name_alpha_normalization':'Erase only forallE/lam/letE binder-name fields; preserve bvar indices, constants, universes, binderInfo and expression constructors exactly.','private_module_normalizations':normalizations,'records':[{'name':n,'old_owner':old[n]['owner'].replace('.','/')+'.lean','new_owner':new[n]['owner'].replace('.','/')+'.lean','prior_type_expr_sha256':hashlib.sha256(old[n]['type_expr'].encode()).hexdigest(),'type_expr_sha256':hashlib.sha256(new[n]['type_expr'].encode()).hexdigest(),'data_expr_sha256':hashlib.sha256(new[n]['value_expr'].encode()).hexdigest() if new[n]['value_expr'] is not None else None,'axioms':new[n]['axioms']} for n in sorted(set(old)&set(new))]}
out['added_records']=[{'name':n,'old_owner':None,'new_owner':new[n]['owner'].replace('.','/')+'.lean','type_expr_sha256':hashlib.sha256(new[n]['type_expr'].encode()).hexdigest(),'data_expr_sha256':hashlib.sha256(new[n]['value_expr'].encode()).hexdigest() if new[n]['value_expr'] is not None else None,'axioms':new[n]['axioms']} for n in added]
for n in added:assert set(new[n]['axioms'])<={'propext','Classical.choice','Quot.sound'},n
out['kernel_defeq_obligations']=[x['name']+':'+x['field'] for x in diff]
kernel_path=rt/'kernel-result.json';kernel=json.loads(kernel_path.read_text()) if kernel_path.exists() else None
sha=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
kernel_ok=bool(kernel and kernel['exit_code']==0 and kernel['obligations']==out['kernel_defeq_obligations'] and kernel['before_json_sha256']==sha(rt/'before-full-expressions.json') and kernel['after_json_sha256']==sha(rt/'after-full-expressions.json') and kernel['sha256']==sha(r/kernel['path']) and kernel['log_sha256']==sha(r/kernel['log']))
out['all_types_and_data_definitionally_equal']=not missing and set(added)==allowed and (not diff or kernel_ok)
out['compiler_private_proof_relocations']=[kernel['private_proof_relocation']] if kernel_ok else []
(rt/'expression-comparison.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k in ('missing','added','records_before','records_after','data_bodies','all_types_and_data_identical','all_types_and_data_definitionally_equal')},ensure_ascii=False))
print('Kernel transports',len(diff),'verified',kernel_ok)
assert out['all_types_and_data_definitionally_equal']
