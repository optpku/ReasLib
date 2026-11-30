/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Basic.Finite.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent

/-!
# A residual-space factorization counterexample

For a field `k` and an infinite profinite group `G`, the translation quotient
`X = Y / Γ` of `Y = Spec(LocallyConstant G k)` is a one-point algebraic space whose
origin `k`-point is a monomorphism, but the projection `q : Y ⟶ X` does not factor
through any `Spec(K) ⟶ X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Points
open AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation

end AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation
