/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Crystalline.Connection.Affine
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.Map
public import ReasLib.LinearAlgebra.ExteriorPower.SemilinearForms
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import ReasLib.RingTheory.AdicCompletion.FilteredAdditive

/-!
# Completed divided-power one-forms

A completed crystalline envelope carries an algebra structure over the base
ring through its specified structure map. The module defines its completed
relative PD one-forms by taking the p-adic completion of the module of
divided-power differentials.
-/

@[expose] public section
open KaehlerDifferential.DeRham
open AlgebraicGeometry CategoryTheory Opposite
open CrystallineModuleSheaf CechCrisCover
open AlgebraicGeometry.Scheme.Crystalline
universe u

namespace CrystallineStagePDConnection

variable {p : ℕ} [Fact p.Prime]
variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable (hIC : Ideal.map (algebraMap A C) IA = ⊥) (hpnil : IsNilpotent (p : C))
variable {X : Scheme.{u}} (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (x₀ : X ⟶ I.subscheme) (eX : Spec (.of C) ⟶ X)
variable (heX : eX ≫ x₀ ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C)))
variable (hI : I = DividedPowers.affineIdeal (I := IA))
variable (hγ : DividedPowers.IsDPMorphism γA
  (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) (Scheme.ΓSpecIso (.of A)).inv.hom)
variable (ho : IsOpenImmersion eX)
variable (Z : CompletedCrisObject p A IA γA C (algebraMap A C) hIC hpnil)

/-- The completed envelope has its specified base algebra structure. -/
noncomputable instance envelopeAlgebra : Algebra A Z.B := Z.base.toRingHom.toAlgebra

/-- The completed PD one-forms on the completed envelope. -/
noncomputable abbrev completedOneForms :=
  AdicCompletion (Ideal.span {(p : Z.B)}) (ambientDividedPowerDifferential (A := A) (B := Z.B) Z.B.dividedPowers)

end CrystallineStagePDConnection
