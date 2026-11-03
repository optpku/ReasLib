/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealPower.Graded
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Product
public import ReasLib.Algebra.Module.IdealPower.Submodule
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent

/-!
# Ideal-power comparison for cohomology over an affine base

This module packages the inverse systems `H^p(X, I^n F)` and `I^n H^p(X, F)`, the
multiplication map, and the shifted comparison data over an affine base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.IdealPowerCohomology

variable {A : Type u} [CommRing A]
variable {X : Scheme.{u}}
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

namespace Comparison

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end Comparison

section ExistsComparison

variable [hA : IsNoetherianRing A]

include hA

end ExistsComparison

end AlgebraicGeometry.Scheme.Hom.IdealPowerCohomology
