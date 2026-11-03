/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Correspondence.GraphEvaluation

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 45.3.9
Let `f : Y ⟶ X` be a morphism of smooth projective schemes over `k`. Assume `X` and `Y`
equidimensional of dimensions `d` and `e`. Denote `a = [Γ_f] ∈ Corr^0(X, Y)` and
`aᵗ = [Γ_fᵗ] ∈ Corr^{d-e}(Y, X)`. Set `η_X = [Γ_{X ⟶ X ⨯ X}] ∈ Corr^0(X ⨯ X, X)`,
`η_Y = [Γ_{Y ⟶ Y ⨯ Y}] ∈ Corr^0(Y ⨯ Y, Y)`, `[X] ∈ Corr^{-d}(X, Spec(k))`, and
`[Y] ∈ Corr^{-e}(Y, Spec(k))`. The diagram with `a ⊗ id`, `id ⊗ aᵗ`, `η_X`, `η_Y`,
`[X]`, and `[Y]` is commutative in the category of correspondences. -/

