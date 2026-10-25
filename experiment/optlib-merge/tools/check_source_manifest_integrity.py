"""Read-only adversarial checks for source-only dependency and audit evidence."""
from pathlib import Path
from copy import deepcopy
from unittest.mock import patch
import json
from proof_imports import imports
from proof_manifest_guard import verify_source_only_manifest
from owner_revisions import State,digest,canonical_digest
R=Path(__file__).resolve().parents[3]
def rejected(call,reason):
 try:call()
 except ValueError as e:
  assert reason in str(e),(reason,str(e));return
 raise AssertionError('Corrupt source-only evidence accepted: '+reason)
def main():
 assert imports('/- header note -/ import Mathlib.Data.Real.Basic\n#check ℝ')==['Mathlib.Data.Real.Basic']
 assert imports('/- outer /- nested -/ comment -/\nimport «experiment».«optlib-merge».tests.X\nnamespace X')==['experiment.optlib-merge.tests.X']
 rejected(lambda:imports('import Mathlib.Data.Real.Basic\nMathlib.Logic.Basic\n#check ℝ'),'Noncanonical')
 D=R/'experiment/optlib-merge/docs';revision=json.loads((D/'owner-revisions.json').read_text())['revisions'][-1];v=json.loads((R/revision['validation']['path']).read_text());p=json.loads((R/revision['plan']['path']).read_text());prior=json.loads((R/revision['prior_validation']['path']).read_text());assert 'proof_source_manifest' in v
 run=lambda vv,state=None:verify_source_only_manifest(R,revision,state or State(R),p,vv,prior,digest,canonical_digest)
 run(v)
 bad=deepcopy(v);bad['certificate_checks']=prior['certificate_checks'];rejected(lambda:run(bad),'Missing or extra fresh proof record')
 fresh=next(x for x in v['certificate_checks'] if x not in prior['certificate_checks']);bad=deepcopy(v);bad['checked_records']=[x for x in bad['checked_records'] if x!=fresh];rejected(lambda:run(bad),'missing from checked records')
 original=Path.read_bytes;log=R/fresh['log']
 with patch.object(Path,'read_bytes',lambda self,*a,**kw:original(self,*a,**kw)+b'\n' if self==log else original(self,*a,**kw)):
  rejected(lambda:run(v),'actual log changed')
 old=R/next(x for x in prior['current_lean_files'] if x.startswith('ReasLib/') and x.endswith('.lean'))
 with patch.object(Path,'read_bytes',lambda self,*a,**kw:original(self,*a,**kw)+b'\n' if self==old else original(self,*a,**kw)):
  rejected(lambda:run(v),'Old source changed')
 print(json.dumps({'result':'passed','checks':['comment_same_line_import','nested_comment_import','multiline_noncanonical_rejected','valid_fresh_manifest','omitted_new_recovery_rejected','unchecked_new_recovery_rejected','changed_fresh_log_rejected','old_public_mutation_rejected']}))
if __name__=='__main__':main()
