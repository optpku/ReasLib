/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion
public import Mathlib.Algebra.Group.Center
public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Tensor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Background for Chow Chern class theory

This module re-exports the background for working with Chern classes of finite
locally free modules. It brings together completed Chow cohomology, restriction
of bivariant classes, and the relative first Chern class construction, along
with ring centers, biproducts of scheme modules, and tensor products of finite
locally free modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators DirectSum MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass

section Homogeneous

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

end Homogeneous

variable {S : Scheme.{u}} (δ : S → ℤ)
variable [UniversallyCatenary S] [IsDimensionFunction δ]

namespace Theory

end Theory

end AlgebraicGeometry.ChernClass
