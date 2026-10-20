# ReasLib multibook experiment

## Optlib merge branch boundary

For this Optlib integration task, all edits, commits and pushes must stay on the
exact branch `optlib-merge`. Before writing or committing, verify the current
branch. Do not modify, push, merge into, rename or delete `main` or any other
branch. Other branches may be read for
reference. Do not create additional working branches or open/merge a PR into
another branch without an explicit new instruction from the user.

Track every Optlib source declaration in `docs/optlib-integration/merge-list.json`
and regenerate the user-facing `MERGE_LIST.md` after progress changes. Preserve
source identities, failed items and prior decisions. Mark an item merged only
with target mapping and evidence for source-contract review, proof, source
recovery, consumer regression and axiom audit. A scan or plan is not a merge.

Use the pinned external M2F multibook branch. Preserve source provenance and existing proofs. Keep runtime logs, credentials, dependencies and caches outside Git. Do not run lake build. Check modules with lake env lean and prepare the required import closure serially. No axiom, sorry, sorryAx or admit may enter accepted proof units. Full textbook coverage and a small pilot are separate acceptance scopes. The ongoing Lebl task in ReasLibSources is independent and must not be altered.

Source coverage and integration granularity are distinct. Preserve all original
source IDs; use `integration-units.json` for many-to-many decomposition/reuse.
Read `docs/optlib-integration/DECOMPOSITION.zh-CN.md` before planning a unit.
Freeze interfaces and source mappings before acceptance. A source cannot be
marked merged while required child units are pending, or without its own full
source-recovery certificate. Regenerate both MERGE_LIST.md and MERGE_UNITS.md.
