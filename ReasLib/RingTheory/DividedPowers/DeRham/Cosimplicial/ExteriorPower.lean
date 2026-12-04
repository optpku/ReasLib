/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DeRham.Cosimplicial
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-!
# Imports for exterior powers of cosimplicial divided-power differentials

This module re-exports the cosimplicial de Rham setup for a polynomial
presentation, including the degreewise adic completions of divided-power
envelopes and their relative divided-power differential modules. It also
re-exports the monoidal structure on presheaves of modules.
-/

@[expose] public section

open CategoryTheory Opposite PresheafOfModules

noncomputable section

universe u

variable {A : Type u} [CommRing A]
variable (p : ℕ) [pPrime : Fact (Nat.Prime p)]
variable [baseLocal : Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable (I : Ideal A) (γ : DividedPowers I)
variable {C : Type u} [CommRing C] [Algebra A C]
variable {ι : Type u} (π : MvPolynomial ι A →ₐ[A] C)
variable (hπ : Function.Surjective π)
variable (hIC : Ideal.map (algebraMap A C) I = (⊥ : Ideal C))
variable (hpnil : IsNilpotent (p : C))
variable (J : (n : ℕ) → Ideal (MvPolynomial.TensorPower.carrier A ι n))
variable (hJ : ∀ n, J n = RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom)
variable (hIJ : ∀ n, Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) I ≤ J n)
variable (E : (n : ℕ) →
    DividedPowerEnvelope I γ (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) (J n) (hIJ n))

variable (γbar : (n : ℕ) → DividedPowers (Crystalline.dnIdeal p I γ J hIJ E n))
variable (hγbar : ∀ n, DividedPowers.IsDPMorphism (E n).D.dividedPowers (γbar n)
    (algebraMap (E n).D (AdicCompletion (Ideal.span {(p : (E n).D)}) (E n).D)))
variable (i : ℕ)

namespace Crystalline

end Crystalline

