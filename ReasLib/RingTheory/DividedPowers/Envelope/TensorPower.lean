/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.TensorPower
public import ReasLib.RingTheory.DividedPowers.Polynomial
public import ReasLib.RingTheory.DividedPowers.Envelope

/-!
# Tensor powers for polynomial divided-power envelopes

For an envelope of `MvPolynomial ι A`, this module maps the tensor product of
`n + 1` copies of that polynomial algebra over `A` into the divided-power
polynomial algebra over the envelope with variables indexed by `ι × Fin n`.

The zeroth factor maps through the envelope into the coefficients. In each
other factor, the image of a polynomial variable is its coefficient image
minus the corresponding divided-power variable. The tensor product map
combines these evaluations by the universal property of the tensor product.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace DividedPowerEnvelope.TensorPower

variable {A : Type u} [CommRing A] {ι : Type u}
variable {I : Ideal A} {γ : DividedPowers I} {JP : Ideal (MvPolynomial ι A)}
variable {hIJP : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ JP}
variable (EP : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) JP hIJP)

/-- Embed polynomial coefficients into divided-power polynomials over the envelope. -/
def coefficientMap (n : ℕ) : MvPolynomial ι A →+* DPPolynomial EP.D (ι × Fin n) :=
  (algebraMap EP.D (DPPolynomial EP.D (ι × Fin n))).comp EP.toD

/-- The divided-power polynomial ring with its explicitly induced base-algebra structure. -/
def polynomialAlgebra (n : ℕ) : CommAlgCat A :=
  @CommAlgCat.of A _ (DPPolynomial EP.D (ι × Fin n)) _
    (((coefficientMap EP n).comp (algebraMap A (MvPolynomial ι A))).toAlgebra)

/-- The zeroth slot embeds coefficients; a positive slot subtracts its indexed variable. -/
def slotMap (n : ℕ) (j : Fin (n + 1)) : MvPolynomial ι A →ₐ[A] polynomialAlgebra EP n :=
  Fin.cases
    { toRingHom := coefficientMap EP n, commutes' := fun _ ↦ rfl }
    (fun k ↦ MvPolynomial.aeval (fun i ↦
      coefficientMap EP n (MvPolynomial.X i) - DPPolynomial.X EP.D (i, k))) j

/-- Evaluate the canonical finite tensor product in the divided-power polynomial ring. -/
def tensorMap (n : ℕ) : MvPolynomial.TensorPower.carrier A ι n →+* DPPolynomial EP.D (ι × Fin n) :=
  (MvPolynomial.TensorPower.liftSlots A ι n (slotMap EP n)).toRingHom

variable {C : Type u} [CommRing C] [Algebra A C]
variable (π : MvPolynomial ι A →ₐ[A] C) (hJP : JP = RingHom.ker π.toRingHom)
variable (n : ℕ) {Jn : Ideal (MvPolynomial.TensorPower.carrier A ι n)}
variable (hJn : Jn = RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom)
variable {hIJn : Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) I ≤ Jn}
variable (En : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) Jn hIJn)

end DividedPowerEnvelope.TensorPower
