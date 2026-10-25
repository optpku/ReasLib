"""Require both complete-owner audits before the unchanged report renderer."""
from pathlib import Path
import subprocess,sys
R=Path(__file__).resolve().parents[3]
for script in ['audit_expanded_owners.py','audit_refinement_owners.py','merge_list.py']:
 subprocess.run([sys.executable,'-B','experiment/optlib-merge/tools/'+script],cwd=R,check=True)
print('PASS both complete-owner audits and original report renderer',flush=True)
