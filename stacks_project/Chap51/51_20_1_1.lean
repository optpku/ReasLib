/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.ShortComplex.Pushout
public import Mathlib.Algebra.Category.ModuleCat.Abelian

@[expose] public section

open CategoryTheory

universe u

variable {R : Type u} [Ring R] (r : ℕ) {K K' E M : ModuleCat.{u} R}

/- 51.20.1.1: pushing the short exact presentation
`0 ⟶ K ⟶ Rⁿ ⟶ M ⟶ 0` out along `K ⟶ K'` gives the short exact sequence
`0 ⟶ K' ⟶ E ⟶ M ⟶ 0`. -/

