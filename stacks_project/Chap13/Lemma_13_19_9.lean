/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Horseshoe
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.19.9 (064C)

The projective horseshoe is the dual of the injective horseshoe and is owned by
`CochainComplex.ProjectiveResolution.Horseshoe`.  Its comparison points from the upper resolving
row to the source short complex, with the right projective resolution prescribed in the data.
The chapter file is intentionally a source-facing recall of the neutral structure and row-level
bridges.
-/

open CategoryTheory

/- Canonical data owner and its row/comparison views. -/
@[stacks 064C "projective horseshoe data"]
#check @CochainComplex.ProjectiveResolution.Horseshoe
@[stacks 064C "projective horseshoe row"]
#check @CochainComplex.ProjectiveResolution.Horseshoe.row
@[stacks 064C "projective horseshoe comparison"]
#check @CochainComplex.ProjectiveResolution.Horseshoe.rowComparison
@[stacks 064C "projective horseshoe middle comparison"]
#check @CochainComplex.ProjectiveResolution.Horseshoe.middleComparison

/- The three comparison components are exposed separately for fine-grained downstream reuse. -/

/- Prescribed-right and common strict upper-bound refinements. -/

/- Source-facing existential bridges. -/

