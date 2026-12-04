/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Tensor maps and contractions for adic connections

A linear map of coefficient modules over the completed ring induces a map on their
completed tensor products with completed one-forms. A linear functional on the completed
one-forms also defines a contraction on the ordinary tensor product, sending a pure
tensor to the coefficient multiplied by the value of the functional on the form.
-/

@[expose] public section

noncomputable section

open CategoryTheory DPPolynomial.DeRham
open scoped TensorProduct

universe u

namespace Connection.Adic

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} {δ : DividedPowers J} {p : ℕ}
variable {M N P Q : Type u} [AddCommGroup M] [Module (completedRingB B p) M]
variable [AddCommGroup N] [Module (completedRingB B p) N]
variable [AddCommGroup P] [Module (completedRingB B p) P]
variable [AddCommGroup Q] [Module (completedRingB B p) Q]

/-- A linear coefficient map induces a map on completed tensors with one-forms. -/
def tensorMap (f : M →ₗ[completedRingB B p] N) :=
  AdicCompletion.map (principalIdealB (completedRingB B p) p)
    (TensorProduct.map f
      (LinearMap.id : exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
        exteriorPower.completedForm B p (formB A B δ) 1))

namespace Hom

end Hom

set_option backward.isDefEq.respectTransparency false in
/-- A coordinate functional contracts a tensor of coefficients and completed one-forms. -/
def contraction
    (coord : exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
      completedRingB B p) :
    M ⊗[completedRingB B p] exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p] M :=
  TensorProduct.lift (((LinearMap.lsmul (completedRingB B p) M).comp coord).flip)

end Connection.Adic
