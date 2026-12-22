/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom

/-!
# Sums of effective Cartier divisors

This file owns the sum of two effective Cartier divisors at the ideal-sheaf-data layer.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- The sum of two ideal-sheaf data is defined by their product. -/
def effectiveCartierDivisorSum {X : Scheme.{u}}
    (D₁ D₂ : X.IdealSheafData) : X.IdealSheafData :=
  D₁ * D₂

/-- The sum of two ideal-sheaf data is their product. -/
@[simp] theorem effectiveCartierDivisorSum_eq {X : Scheme.{u}}
    (D₁ D₂ : X.IdealSheafData) :
    effectiveCartierDivisorSum D₁ D₂ = D₁ * D₂ :=
  rfl

/-- The ideal sheaf of a divisor sum is the product ideal sheaf. -/
@[simp] theorem ideal_effectiveCartierDivisorSum {X : Scheme.{u}}
    (D₁ D₂ : X.IdealSheafData) :
    (effectiveCartierDivisorSum D₁ D₂).ideal = D₁.ideal * D₂.ideal :=
  rfl

end AlgebraicGeometry
