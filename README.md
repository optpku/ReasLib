# ReasLib

Private, incrementally extensible Lean library built from existing textbook formalizations using the M2F multibook branch.

## Initial experiment

- Engine: imathwy/M2F, codex/reaslib-multibook-dashboard, commit 35565ffb95dcd0c4ead20bc5b602c38488365bd2.
- Sources: optpku/ReasBook v4.30.0, commit f9674e6420188b5921fdbff7917aaf0e10cfa8a0.
- Books: Lebl, Introduction to Real Analysis Volume I (2025); Beck, First-Order Methods in Optimization (2017).
- Both complete source trees are retained in Books/. A comment-aware lexical scan found no sorry, sorryAx, admit, or axiom in either selected tree.
- The initial frozen batch contains two named declarations per book. It tests parallel integration into one target, not full-textbook acceptance.
- Selected source modules passed individual Lean 4.30.0 compilation before launch.
- Provider: existing authorized configured-provider Responses proxy, actual smoke model deepseek-v4-pro-0813; dedicated task state. Default configured-provider endpoint was unreachable from Tokyo and was not used for the batch.
- Source completion percentages in upstream README files are claims; this pilot does not independently audit every original textbook item.

## Boundaries

The ongoing Lebl formalization and its history belong to wl-ma/ReasLibSources. This repository does not receive that task's checkpoint sync. Runtime credentials, model logs, compiled caches, and temporary candidates remain on Tokyo outside Git.

## Verification

experiment/provenance.json pins code and sources. experiment/source-index.json records every Lean source file. The frozen input, selection audit and dependency plan are in experiment/. Runtime strict audit and consumer compile results must pass before reporting accepted integration. Semantic substitution and full repository regression remain separate acceptance requirements.

Original source licensing is preserved in experiment/SOURCE_LICENSE. New library content retains source provenance.
