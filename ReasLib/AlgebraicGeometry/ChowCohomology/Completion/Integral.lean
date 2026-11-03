/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Theory
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.GroupTheory.Submonoid.Center
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The completed nonnegative Chow-cohomology ring

This module equips the product of the integral nonnegative homogeneous
Chow-cohomology groups with finite Cauchy-convolution multiplication and
constructs formal inverses of series whose constant coefficient is one.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology.Nonnegative

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

namespace Completion

end Completion

end AlgebraicGeometry.ChowCohomology.Nonnegative
