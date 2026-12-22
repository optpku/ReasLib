/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.WeakSheafification
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.Ring.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection

/-! # Canonical elimination of invertible denominators

The inverse is tied to the actual denominator-one map. Its localization
certificate is proved from invertibility of the displayed scalars; there is
no new existence or choice of an unrelated comparison map.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PullbackFactory

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.UnitDenominators

section Algebra

variable {R : Type u} [CommRing R] (D : Submonoid R)
    (M : Type v) [AddCommGroup M] [Module R M]
    (hD : ∀ d : D, IsUnit (d : R))

include hD in
/-- When the actual denominators are units, the identity already has the localization property. -/
theorem identity_isLocalized : IsLocalizedModule D (LinearMap.id : M →ₗ[R] M) where
  map_units d := (hD d).map (algebraMap R (Module.End R M))
  surj m := ⟨(m, 1), by simp⟩
  exists_of_eq h := ⟨1, by simpa using h⟩

/-- The specified localization map contracts to the original module. -/
def collapse : LocalizedModule D M ≃ₗ[R] M := by
  -- Local instance justification (proof-local temporary data): Since every supplied denominator is a unit, the fixed identity map on M has the stated localization property and its canonical comparison is invertible.
  letI := identity_isLocalized D M hD
  exact IsLocalizedModule.iso D (LinearMap.id : M →ₗ[R] M)

theorem collapse_mk_one (m : M) : collapse D M hD (LocalizedModule.mk m 1) = m := by
  -- Local instance justification (proof-local temporary data): Since every supplied denominator is a unit, the fixed identity map on M has the stated localization property and its canonical comparison is invertible.
  let := identity_isLocalized D M hD
  exact IsLocalizedModule.iso_mk_one D (LinearMap.id : M →ₗ[R] M) m

/-- The inverse is exactly the denominator-one constructor. -/
theorem collapse_symm (m : M) : (collapse D M hD).symm m = LocalizedModule.mk m 1 := by
  apply (collapse D M hD).injective
  rw [LinearEquiv.apply_symm_apply, collapse_mk_one]

/-- On a genuine fraction, evaluation clears precisely its displayed denominator. -/
theorem collapse_clears (m : M) (d : D) :
    (d : R) • collapse D M hD (LocalizedModule.mk m d) = m := by
  rw [← map_smul]
  have hc : (d : R) • (LocalizedModule.mk m d : LocalizedModule D M) =
      LocalizedModule.mk m 1 := by
    rw [LocalizedModule.smul'_mk]
    exact LocalizedModule.mk_cancel d m
  rw [hc, collapse_mk_one]

end Algebra

section Space

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

end Space

end AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.UnitDenominators
