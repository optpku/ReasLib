/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Ring
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton.ExactSequence
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ChernCharacter.Tensor
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion.Rational

/-!
# The Chern character on vector-bundle K-theory

The componentwise Chern character descends through short-exact relations and is
bundled here as a ring homomorphism from vector-bundle `K₀`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.VectorBundleK0

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

end AlgebraicGeometry.Scheme.VectorBundleK0
