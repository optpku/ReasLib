/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.BaseSections
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.Crystalline.Affine

/-!
# Crystalline coefficients over an affine base

For `Spec A`, the global sections isomorphism gives a map from `A` to the
universe-lifted base ring used for crystalline coefficients. Restriction along
this map gives a functor to the derived category of `A`-modules.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
universe u
namespace CrystallineModuleDerivedSections
variable (A : Type u) [CommRing A]

/-- The actual map from A to the universe-lifted global functions of
Spec A used by crystalline global sections. -/
noncomputable def baseRingMap : A →+* CrystallineCoefficients.baseRing (Spec (.of A)) :=
  ULift.ringEquiv.symm.toRingHom.comp (Scheme.ΓSpecIso (.of A)).inv.hom

/-- Restrict the actual crystalline base action along ΓSpecIso, retaining
A-linear morphisms in the derived category. -/
noncomputable def baseRestriction :
    DerivedCategory (ModuleCat.{u + 1} (CrystallineCoefficients.baseRing (Spec (.of A)))) ⥤
      DerivedCategory (ModuleCat.{u + 1} A) :=
  (ModuleCat.restrictScalars (baseRingMap A)).mapDerivedCategory

end CrystallineModuleDerivedSections

open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf CrystallineCoefficients

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable {X : Scheme.{u}} (x₀ : X ⟶ I.subscheme)
variable (s : Spec (.of A) ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))

variable (hp : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

end AlgebraicGeometry.Scheme.Crystalline
