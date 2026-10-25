from pathlib import Path
import json,re,hashlib,subprocess,time
r=Path('/Users/chenyi/Desktop/ReasLib');b=r/'experiment/optlib-merge';rt=b/'runtime/architecture';prior=json.loads((b/'docs/batches/l1space-validation.json').read_text());plan=json.loads((b/'docs/architecture-001-plan.json').read_text());relocation=json.loads((b/'relocation.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();(rt/'compile').mkdir(exist_ok=True);(rt/'certificates').mkdir(exist_ok=True)
assert subprocess.check_output(['git','branch','--show-current'],cwd=r,text=True).strip()=='optlib-merge'
imp=re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)',re.M)
def rewrite(s):
 def replace(m):
  p=m[2].replace('.','/')+'.lean'
  return '\n'.join(m[1]+q[:-5].replace('/','.') for q in plan['moves'][p]) if p in plan['moves'] else m[0]
 return re.sub(r'^(\s*(?:public\s+)?(?:meta\s+)?import\s+)([\w.]+)[ \t]*$',replace,s,flags=re.M)
def resolve(s):
 p=r/s
 if p.exists():return p
 for x in relocation['files']:
  if x['old_path']==s:return r/x['new_path']
 x=relocation['ignored_runtime_prefix']
 assert s.startswith(x['old_path']+'/'),s
 return r/x['new_path']/s[len(x['old_path'])+1:]
# Freeze every input that can change elaboration or acceptance scope. No unbound
# historical partial record is reusable under this checker.
context_paths=[r/'lean-toolchain',r/'lake-manifest.json',b/'docs/architecture-001-plan.json',rt/'core-results.json',Path(__file__).resolve()]
context_paths+=sorted((r/'ReasLib').rglob('*.lean'))+[r/'ReasLib.lean']+sorted((r/'Books').rglob('*.lean'))+sorted((b/'tests').rglob('*.lean'))
context_paths+=sorted((r/'.lake/packages').rglob('*.lean'))
run_context={'inputs':{str(p.relative_to(r)):sha(p) for p in context_paths},'dependency_source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=r/'.lake/packages/mathlib',text=True).strip()}
run_context_sha256=hashlib.sha256(json.dumps(run_context,sort_keys=True).encode()).hexdigest()
(rt/'consumer-run-context.json').write_text(json.dumps({'sha256':run_context_sha256,**run_context},ensure_ascii=False,indent=2)+'\n')
partial=rt/'consumer-partial.json';cache={x['path']:x for x in json.loads(partial.read_text())} if partial.exists() else {};records=[]
def check(p,kind,original=None):
 relative=str(p.relative_to(r))
 # Books supports both historical module roots. Compile each name that exists
 # in the import graph: the kernel module name cannot be repaired by copying an olean.
 variants=[(relative, None)]
 if relative.startswith('Books/'):
  variants.append((relative[len('Books/'):], 'Books'))
 cached=cache.get(relative)
 outputs=[r/'.lake/build/lib/lean'/Path(q).with_suffix('.olean') for q,root in variants]
 if cached and cached['kind']==kind and cached.get('run_context_sha256')==run_context_sha256 and cached['sha256']==sha(p) and sha(r/cached['log'])==cached['log_sha256'] and all(x.exists() for x in outputs) and cached.get('module_roots')==[v[1] for v in variants]:
  records.append(cached);return
 log=rt/'compile'/(relative.replace('/','_')+'.log');commands=[];start=time.monotonic();code=0
 with log.open('w') as f:
  for (q,root),dest in zip(variants,outputs):
   dest.parent.mkdir(parents=True,exist_ok=True)
   cmd=['lake','env','lean','-DrelaxedAutoImplicit=false']
   if root:cmd+=['--root='+root]
   cmd+=['-o',str(dest.relative_to(r)),relative];commands.append(cmd)
   code=subprocess.call(cmd,cwd=r,stdout=f,stderr=subprocess.STDOUT)
   if code:break
 record={'run_context_sha256':run_context_sha256,'path':relative,'kind':kind,'sha256':sha(p),'commands':commands,'module_roots':[v[1] for v in variants],'exit_code':code,'seconds':round(time.monotonic()-start,3),'log':str(log.relative_to(r)),'log_sha256':sha(log),'prior_certificate':original}
 print(kind,relative,code,flush=True)
 if code:print(log.read_text(),flush=True);raise SystemExit(code)
 if kind=='source_certificate':
  axioms=[]
  for part in re.findall(r'depends on axioms: \[([^\]]*)\]',log.read_text()):axioms+=re.findall(r'[A-Za-z_][A-Za-z_.]*',re.sub(r'\.\{[^}]*\}','',part))
  assert set(axioms)<={'propext','Classical.choice','Quot.sound'},(relative,set(axioms))
 records.append(record);partial.write_text(json.dumps(records,ensure_ascii=False,indent=2)+'\n')
# Recheck every previously certified recovery/smoke/fulltype/axiom body, not just imports.
for i,x in enumerate(prior['certificate_checks']):
 old=resolve(x['path'])
 if 'runtime' in old.parts:
  assert sha(old)==x['sha256'],old
  p=rt/'certificates'/f'{i:03d}_{old.name}';p.write_text(rewrite(old.read_text()))
 else:
  p=old
  base=subprocess.check_output(['git','show',plan['base_commit']+':'+str(p.relative_to(r))],cwd=r)
  assert hashlib.sha256(base).hexdigest()==x['sha256'],p
 check(p,'source_certificate',x['path'])
for name in ['ArchitectureAlgebraSmoke.lean','ArchitecturePublicSmoke.lean','ArchitectureRootSmoke.lean']:
 check(b/'tests'/name,'architecture_smoke')
# Every affected Book and its complete Book import prerequisites, plus selected historical consumers.
core=json.loads((rt/'core-results.json').read_text());changed={x['path'][:-5].replace('/','.') for x in core if x['architecture_evidence']=='fresh_serial_compile'}
books=list((r/'Books').rglob('*.lean'));aliases={}
for p in books:
 aliases[str(p.relative_to(r).with_suffix('')).replace('/','.')]=p
 aliases[str(p.relative_to(r/'Books').with_suffix('')).replace('/','.')]=p
affected={p for p in books if set(imp.findall(p.read_text()))&changed}
# Scope: all direct affected consumers plus their full prerequisite closure;
# unrelated transitive chapter/book aggregators remain outside this migration transaction.
for x in prior['book_consumers']:affected.add(resolve(x['path']))
ordered=[];seen=set();visiting=set()
def visit(p):
 if p in seen:return
 assert p not in visiting,p
 visiting.add(p)
 for dep in imp.findall(p.read_text()):
  if dep in aliases:visit(aliases[dep])
 visiting.remove(p);seen.add(p);ordered.append(p)
for p in sorted(affected):visit(p)
for p in ordered:check(p,'book_consumer' if p in affected else 'book_import_prerequisite')
x=prior['legacy_orbit_contract'];p=resolve(x['path']);
if 'runtime' in p.parts:
 q=rt/'certificates'/'legacy-orbit.lean';q.write_text(rewrite(p.read_text()));p=q
check(p,'legacy_orbit_contract',x['path'])
assert all(sha(r/p)==h for p,h in run_context['inputs'].items()),'Consumer run context changed during compilation'
(rt/'consumer-results.json').write_text(json.dumps(records,ensure_ascii=False,indent=2)+'\n');print('PASS CONSUMERS',len(records),'certificates',len(prior['certificate_checks']),'affected_books',len(affected),'book_closure',len(ordered),flush=True)
