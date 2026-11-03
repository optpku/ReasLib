/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.MinimalPrime

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 47.16.11: if `p` is a minimal prime of a Noetherian local ring `A` with
`ringKrullDim (A ⧸ p.1) = e`, then the localization at `p` of degree-`i` homology of a
normalized dualizing complex `ω` is nontrivial exactly when `i = -(e : ℤ)`. -/

