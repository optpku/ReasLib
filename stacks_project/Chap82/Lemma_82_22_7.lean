/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.RefinedGysin.ClosedSubspace
import StacksCheckRecall

/-!
# Gysin pullback of closed-subspace cycles

On a good algebraic space, the refined Gysin map of a section of an invertible
module sends the cycle of a closed subspace to the cycle of its scheme-theoretic
intersection with the zero scheme, when that intersection is an effective
Cartier divisor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open Function

noncomputable section

universe u

/- Lemma 82.22.7: In Situation 82.2.1 let `X / B` be good. Let
`(L, s, i : D ⟶ X)` be as in Definition 82.22.1. Let `Z ⊂ X` be a closed
subspace such that `dim_δ(Z) ≤ k + 1` and such that `D ∩ Z` is an effective
Cartier divisor on `Z`. Then `i*([Z]_{k+1}) = [D ∩ Z]_k` in `CH_k(D)`. -/

