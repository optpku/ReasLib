/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic

/-!
# Tensor maps and contractions for adic connections

A linear map of coefficient modules over the completed ring induces a map on their
completed tensor products with completed one-forms. A linear functional on the completed
one-forms also defines a contraction on the ordinary tensor product, sending a pure
tensor to the coefficient multiplied by the value of the functional on the form.
-/

@[expose] public section

noncomputable section

open DPPolynomial.DeRham KaehlerDifferential.DeRham
open scoped TensorProduct

universe u

namespace Connection.Adic

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} {δ : DividedPowers J} {p : ℕ}
variable {M N : Type u} [AddCommGroup M] [Module (completedRingB B p) M]
variable [AddCommGroup N] [Module (completedRingB B p) N]

/-- A linear coefficient map induces a map on completed tensors with one-forms. -/
def tensorMap (f : M →ₗ[completedRingB B p] N) :
    completedTensor (completedRingB B p) p M
      (exteriorPower.completedForm B p (ambientDividedPowerDifferential (A := A) δ) 1)
      →ₗ[completedRingB (completedRingB B p) p]
    completedTensor (completedRingB B p) p N
      (exteriorPower.completedForm B p (ambientDividedPowerDifferential (A := A) δ) 1) :=
  AdicCompletion.map (AdicCompletion.principalIdeal (completedRingB B p) p)
    (f.rTensor (exteriorPower.completedForm B p (ambientDividedPowerDifferential (A := A) δ) 1))

/-- A coordinate functional contracts a tensor of coefficients and completed one-forms. -/
def contraction
    (coord : exteriorPower.completedForm B p (ambientDividedPowerDifferential (A := A) δ) 1
      →ₗ[completedRingB B p]
      completedRingB B p) :
    M ⊗[completedRingB B p] exteriorPower.completedForm B p (ambientDividedPowerDifferential (A := A) δ) 1
      →ₗ[completedRingB B p] M :=
  TensorProduct.lift (((LinearMap.lsmul (completedRingB B p) M).comp coord).flip)

end Connection.Adic
