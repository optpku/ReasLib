# Isolated stacks integration

Status: compilation passed on 2026-11-02. All 46,919 modules passed with zero
failures or blocked modules. This branch has not been merged into main.

## Inputs

- ReasLib main: 5d4ae8d898ded949a809bd2427eb05dc460aea9f.
- optpku/stacks main: 15c3fe52db3ef9e5cbc00832ca517adb70910992.
- Candidate: integration/stacks-lean432-20261102.
- Lean: v4.32.0.
- mathlib: 81a5d257c8e410db227a6665ed08f64fea08e997 (v4.32.0).
- check_recall_tag: 32f364c5c74fda7630e14d3593ff2e7a5319adee.

Both Git histories are retained. The original stacks README and license are
preserved alongside this record. Existing unfinished proofs remain unchanged.

## Layout and compilation scope

ReasLib contains the original 520 public modules and the 25,583 stacks public
modules. No source paths overlapped. ReasLibStacks imports the original ReasLib
root and the stacks umbrella. stacks_project retains 20,813 source-facing modules.
The combined compilation covers 46,919 modules, including three root modules.
Historical Books and experiment files are retained; they are not part of this
public-library and stacks_project compilation scope.

The old ReasLib root remains available for existing users. Import individual
modules for normal use. The default Lake targets also include ReasLibStacks and
stacks_project.

## Lean 4.30 to 4.32 compatibility

The original ReasLib public modules required compatibility edits:

- Restore the previous definitional unfolding behavior with simpa using! and
  convert!, where the newer reducible transparency default rejected old proofs.
- Update renamed mathlib imports and theorem names.
- Replace invalid instance registrations with explicitly applicable declarations,
  retaining their names, arguments, mathematical statements and proofs.
- Disambiguate simplification, indentation and repeated named tactic holes.

These compatibility edits do not add sorry or axioms. The 521-module original
ReasLib check, including its root, has passed with Lean/mathlib 4.32.0.

## Large structure-sheaf constructions

Two stacks definitions repeatedly expanded very large concrete sheaf structures
during kernel checking. Their constructions are now instantiated through generic
helpers: restrictPresheafToSheaf and sheafMapToContinuousPushforward. The original
definitions retain their types and constructions; no new sorry or axioms were
introduced. Both changed modules passed isolated Lean checks before rejoining the
combined dependency build.

## Build

Use the pinned toolchain and dependencies:

    lake exe cache get
    lake build

The integration build uses a bounded, dependency-ordered Lean compilation.
Successful results are reused only when source hashes still match and all local
dependencies remain valid. The final combined umbrella checks simultaneous
imports. Acceptance of existing sorry is deliberate and does not certify those
unfinished proofs.

## Before a future main release

The deployed backend snapshot helper currently limits a public snapshot to
20,000 files (snapshots.project_files). This combined library exceeds that limit.
The backend large-library limit and corresponding resource configuration must be
adjusted before using this candidate as the service main library. This isolated
source integration does not change the service main branch or its toolchain.
