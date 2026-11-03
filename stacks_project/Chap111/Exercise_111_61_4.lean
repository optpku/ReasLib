/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.Genus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (X : SchemeOverField k)
    [Curve X]  (points : Fin n → X.left)
    (points_injective : Function.Injective points)
    (points_singular : ∀ index, points index ∈ Sing(X.left))

/- Exercise 111.61.4: over an algebraically closed field `k`, if `X` is a projective
curve with `n` pairwise distinct singular points, the genus of its normalization is
at most `-n + dim_k H¹(X, 𝒪_X)`. -/

