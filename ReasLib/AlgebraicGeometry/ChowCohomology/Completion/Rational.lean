/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.Rational
public import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# The rational completed nonnegative Chow-cohomology ring

This module equips the product of the rationalized nonnegative homogeneous
Chow-cohomology groups with finite Cauchy-convolution multiplication.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology.Nonnegative

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

namespace RationalCompletion

end RationalCompletion

end AlgebraicGeometry.ChowCohomology.Nonnegative
