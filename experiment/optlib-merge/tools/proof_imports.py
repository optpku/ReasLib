"""Parse the restricted one-import-per-line Lean header used by source certificates.

Nested block/line comments are removed while preserving newlines. Noncanonical
module continuation lines are rejected, rather than silently omitted from a DAG.
"""
import re

def imports(text):
 out=[];i=0;depth=0;quoted=False;escape=False;clean=[]
 while i<len(text):
  a=text[i:i+2];c=text[i]
  if depth:
   if a=='/-':depth+=1;clean.extend('  ');i+=2;continue
   if a=='-/':depth-=1;clean.extend('  ');i+=2;continue
   clean.append('\n' if c=='\n' else ' ');i+=1;continue
  if quoted:
   clean.append(c)
   if escape:escape=False
   elif c=='\\':escape=True
   elif c=='"':quoted=False
   i+=1;continue
  if c=='"':quoted=True;clean.append(c);i+=1;continue
  if a=='/-':depth=1;clean.extend('  ');i+=2;continue
  if a=='--':
   while i<len(text) and text[i]!='\n':clean.append(' ');i+=1
   continue
  clean.append(c);i+=1
 if depth:raise ValueError('Unclosed Lean block comment')
 header=True
 for line in ''.join(clean).splitlines():
  line=line.strip()
  if not line:continue
  if line in ('module','prelude') and header:continue
  match=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(.+)',line)
  if match:
   if not header:raise ValueError('Import outside canonical certificate header')
   for mod in match[1].split():
    mod=mod.replace('«','').replace('»','')
    if not re.fullmatch(r'[\w.\-]+',mod):raise ValueError('Unparsed import token')
    out.append(mod)
  elif header:
   if not re.match(r'(?:open|noncomputable|namespace|set_option|universe|variable|section|def|theorem|lemma|structure|class|end|private|protected|abbrev|instance|example|attribute|syntax|macro|elab)\b|@\[|#',line):raise ValueError('Noncanonical certificate header: '+line)
   header=False
 return out
