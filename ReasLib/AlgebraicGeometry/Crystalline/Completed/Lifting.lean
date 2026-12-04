/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.StrongLifting
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.EnvelopeConnection
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic.BaseChange
public import Mathlib.CategoryTheory.Equivalence

/-!
# Lifting and base change for completed crystalline coefficients

This module reexports the strong lifting condition for algebras, which lifts
maps through quotients by locally nilpotent ideals. It also exports the
completed coefficient ring of a divided-power envelope and completed
extension of scalars for the associated module constructions.
-/

@[expose] public section

noncomputable section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory DPPolynomial.DeRham
open AlgebraicGeometry.Scheme.Crystalline
open scoped TensorProduct

universe u

namespace CrystallineModuleSheaf.CrisModuleSheaf.Completed.Lifting

variable (p : ℕ) [Fact p.Prime]
variable {A C P : Type u} [CommRing A] [CommRing C] [CommRing P]
variable [Algebra A C] [Algebra A P]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {I : Ideal A} (γ : DividedPowers I)
variable (π : P →ₐ[A] C) (hπ : Function.Surjective π)
variable {J : Ideal P} (hJ : J = RingHom.ker π.toRingHom)
variable (hIC : Ideal.map (algebraMap A C) I = ⊥) (hpnil : IsNilpotent (p : C))
variable {hIJ : Ideal.map (algebraMap A P) I ≤ J}
variable (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)

variable {X : Scheme.{u}} (IS : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (IS.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (x₀ : X ⟶ IS.subscheme) (eX : Spec (.of C) ≅ X)
variable (heX : eX.hom ≫ x₀ ≫ IS.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C)))
variable (hI : IS = DividedPowers.affineIdeal (I := I))
variable (hγ : DividedPowers.IsDPMorphism γ
  (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) (Scheme.ΓSpecIso (.of A)).inv.hom)

end CrystallineModuleSheaf.CrisModuleSheaf.Completed.Lifting
