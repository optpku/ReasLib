/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.TensorPower
public import ReasLib.RingTheory.DividedPowers.Polynomial.Completion
public import ReasLib.RingTheory.Localization.AtPrime.Int

/-!
# Completed divided-power polynomial algebras for tensor powers

The coefficient ring is the `(p)`-adic completion of the envelope of the original
polynomial presentation. `DividedPowerEnvelope.TensorPower.targetAlgebra` forms the
`(p)`-adic completion of the divided-power polynomial ring over these coefficients,
with variables indexed by `ι × Fin n`. Thus the variables are grouped into `n`
families indexed by the original variable type `ι`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace DividedPowerEnvelope.TensorPower

variable {A : Type u} [CommRing A] {ι : Type u}
variable {I : Ideal A} {γ : DividedPowers I} {JP : Ideal (MvPolynomial ι A)}
variable {hIJP : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ JP}
variable (p : ℕ)
variable (EP : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) JP hIJP)
variable {C : Type u} [CommRing C] [Algebra A C]
variable (π : MvPolynomial ι A →ₐ[A] C) (hJP : JP = RingHom.ker π.toRingHom)
variable (n : ℕ) {Jn : Ideal (MvPolynomial.TensorPower.carrier A ι n)}
variable (hJn : Jn = RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom)
variable {hIJn : Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) I ≤ Jn}
variable (En : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) Jn hIJn)

/-- Completed divided-power polynomials over the completed base envelope, with coefficient action. -/
def targetAlgebra : CommAlgCat (AdicCompletion.Nat.ring p EP.D) :=
  CommAlgCat.of (AdicCompletion.Nat.ring p EP.D)
    (AdicCompletion.Nat.ring p (DPPolynomial (AdicCompletion.Nat.ring p EP.D) (ι × Fin n)))

end DividedPowerEnvelope.TensorPower

