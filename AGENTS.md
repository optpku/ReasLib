# ReasLib development

- Mathematical content belongs in `ReasLib/`; preserve existing results, source attribution and licenses.
- Use pinned Lean4.30.0 and mathlib from `lake-manifest.json`. Run targeted `lake env lean` checks serially; do not run `lake build`.
- Accepted formal modules must have complete proofs and no new axioms.
- This task operates only on `optlib-merge`; the user authorized publishing this library cleanup to the same remote branch. Do not modify other branches or force-push.
- Integration records and runtime evidence remain in local, ignored `experiment/` and `logs/`; do not add them to publication commits. If auditing the local Optlib work, also read `experiment/optlib-merge/AGENTS.md` when present.
- The scheduled Optlib task remains paused. This cleanup does not resume mathematical optimization.

- Copyright attribution follows provenance: original ReasLib content is attributed to Wanli Ma by explicit user instruction. Preserve Optlib source authors and do not add one name globally.

- Current algorithm-convergence refinements are local only; do not push or update the PR until the user explicitly authorizes publication.
