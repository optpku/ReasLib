/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Induction
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 75.9.4: let `S` be a scheme. Let `X` be a quasi-compact and quasi-separated
algebraic space over `S`. Let `B ⊂ Ob(X_spaces,étale)`. Let `P` be a property of the
elements of `B`. Assume that every `W ∈ B` is quasi-compact and quasi-separated, if
`W ∈ B` and `U ⊂ W` is quasi-compact open then `U ∈ B`, if `V` is an affine object of
`X_spaces,étale` then `V ∈ B` and `P` holds for `V`, and for every elementary
distinguished square `(U ⊂ W, f : V ⟶ W)` such that `W ∈ B`, `U` is quasi-compact,
`V` is affine, and `P` holds for `U`, `V`, and `U ×_W V`, then `P` holds for `W`.
Then `P` holds for every `W ∈ B`. -/

