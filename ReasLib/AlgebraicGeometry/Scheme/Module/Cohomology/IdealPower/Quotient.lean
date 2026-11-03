/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealPower.AffineComparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler

/-!
# Ideal-power quotient cohomology over an affine base

This module constructs the inverse system `H^p(X, F / I^n F)` and states
kernel control, the Mittag-Leffler condition, and uniform image stabilization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.IdealPowerCohomology.Quotient

variable {A : Type u} [CommRing A]
variable {X : Scheme.{u}}
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

namespace Stabilization

end Stabilization

section ExistsStabilization

variable [hA : IsNoetherianRing A]

include hA

end ExistsStabilization

end AlgebraicGeometry.Scheme.Hom.IdealPowerCohomology.Quotient
