/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Tensor
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Dual

/-!
# Chern polynomial for an endomorphism bundle

`ChernPolynomial.endomorphism` is the universal integer polynomial
`2 * r * c₂ - (r - 1) * c₁ ^ 2` for the second Chern class of the
endomorphism bundle of a rank-`r` bundle. Its variables at indices `0`, `1`,
and `2` represent the rank and the first two Chern classes of the original
bundle, respectively.
-/

@[expose] public section

open CategoryTheory
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernPolynomial

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

/-- The universal polynomial `2 * r * c₂ - (r - 1) * c₁ ^ 2` for the second
Chern class of an endomorphism bundle. -/
def endomorphism : MvPolynomial ℕ ℤ :=
  2 * MvPolynomial.X 0 * MvPolynomial.X 2 -
    (MvPolynomial.X 0 - 1) * MvPolynomial.X 1 ^ 2

end AlgebraicGeometry.ChernPolynomial

namespace AlgebraicGeometry.ChernClass.Theory

end AlgebraicGeometry.ChernClass.Theory
