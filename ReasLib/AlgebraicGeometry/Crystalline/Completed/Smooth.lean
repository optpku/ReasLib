/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic.BaseChange
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.Geometry
public import ReasLib.AlgebraicGeometry.Crystalline.Connection
public import ReasLib.RingTheory.AdicCompletion.Filtration
public import ReasLib.Algebra.Module.IdealPower.Quotient.Hom
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Smooth envelopes over a crystalline base

For a surjection from a smooth `A`-algebra onto the closed-fibre algebra, the
structural map from `A` to the divided-power envelope gives the coefficient
action on that envelope. The module defines this action internally and brings
in adic Taylor maps and the completed crystalline connection framework.
-/

@[expose] public section

noncomputable section

set_option backward.privateInPublic true

open AlgebraicGeometry CategoryTheory DividedPowerEnvelope DPPolynomial.DeRham
open Connection.Adic
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] (p : ℕ) [Fact (Nat.Prime p)]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable (I : Ideal A) (γ : DividedPowers I)
variable {C : Type u} [CommRing C] [Algebra A C]
variable {P' : Type u} [CommRing P'] [Algebra A P']
variable (π' : P' →ₐ[A] C)
variable (hπ' : Function.Surjective π')
variable (J' : Ideal P')
variable (hJ' : J' = RingHom.ker π'.toRingHom)
variable (hIC : Ideal.map (algebraMap A C) I = (⊥ : Ideal C))
variable (hpnil : IsNilpotent (p : C))
variable (hIJ' : Ideal.map (algebraMap A P') I ≤ J')
variable (E' : DividedPowerEnvelope I γ (algebraMap A P') J' hIJ')

variable [Algebra.Smooth A P']

namespace CrystallineModuleSheaf.CrisModuleSheaf.Completed.Smooth

/-- The coefficient action on the smooth envelope determined by its structural map. -/
private abbrev smoothAlgebra : Algebra A E'.D :=
  (E'.toD.comp (algebraMap A P')).toAlgebra

variable {p I γ π' hπ' J' hJ' hIC hpnil hIJ' E' hE'}

variable {X : Scheme.{u}} (IS : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (IS.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (f : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen f))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le f)).op).hom)
variable (x₀ : X ⟶ IS.subscheme) (eX : Spec (.of C) ≅ X)
variable (heX : eX.hom ≫ x₀ ≫ IS.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C)))
variable (hI : IS = DividedPowers.affineIdeal (I := I))
variable (hγ : DividedPowers.IsDPMorphism γ
  (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) (Scheme.ΓSpecIso (.of A)).inv.hom)

end CrystallineModuleSheaf.CrisModuleSheaf.Completed.Smooth
