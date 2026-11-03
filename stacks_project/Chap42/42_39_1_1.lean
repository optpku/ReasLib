/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Tensor

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum MonoidalCategory

noncomputable section

universe u

/- 42.39.1.1: For a finite locally free module `E` of rank `r` and an invertible
module `L`, the `i`-th Chern class of `E ⊗ L` is the corresponding binomial sum in
`ChowCohomology.Nonnegative.ring δ p`. -/

