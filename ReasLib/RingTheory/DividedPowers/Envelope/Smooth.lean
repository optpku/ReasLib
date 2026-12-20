/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.Completion
public import ReasLib.RingTheory.DividedPowers.CrystallineCompletion
public import ReasLib.RingTheory.AdicCompletion.Congruence
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Coefficient maps into completed divided-power envelopes

For a relative envelope with ring `D` over an `A)-algebra `P'`,
`DividedPowerEnvelope.completedBaseMap` takes coefficients into the `p`-adic
completion by composing `A → P' → D` with the completion map.
`DividedPowerEnvelope.polynomialIndex` lifts the finite variable set `Fin n` into the
coefficient universe for polynomial presentations.
-/

@[expose] public section

set_option backward.privateInPublic true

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

namespace DividedPowerEnvelope

/-- The coefficient homomorphism into a completed relative envelope. -/
noncomputable def completedBaseMap : A →+* AdicCompletion (Ideal.span {(p : E'.D)}) E'.D :=
  (algebraMap E'.D (AdicCompletion (Ideal.span {(p : E'.D)}) E'.D)).comp
    (E'.toD.comp (algebraMap A P'))

/-- Universe-lifted finite index of a polynomial presentation `A[y₁, …, yₙ]`,
with its index in the coefficient universe. -/
abbrev polynomialIndex (n : ℕ) : Type u := ULift.{u} (Fin n)

end DividedPowerEnvelope
