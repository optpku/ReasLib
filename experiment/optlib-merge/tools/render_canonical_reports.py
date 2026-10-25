"""Reports after canonical cleanup: unchanged historical replay + strict live audit.

The ordinary renderer targets the old name-preserving history. Run this wrapper
for the explicit canonicalization transaction; never weaken old acceptance guards.
"""
from pathlib import Path
import subprocess,sys,json,hashlib
R=Path(__file__).resolve().parents[3];B=R/'experiment/optlib-merge';RT=B/'runtime/canonical-023'
subprocess.run([sys.executable,'-B','experiment/optlib-merge/tools/replay_canonical_history.py'],cwd=R,check=True)
# Replayed history is re-bound in a new runtime report, not substituted into the
# accepted validation. The accepted historical receipt remains immutable.
subprocess.run([sys.executable,'-B','experiment/optlib-merge/tools/validate_canonical_api.py'],cwd=R,check=True)
print('PASS original historical audits/renderer and current canonical owner/source audit')
