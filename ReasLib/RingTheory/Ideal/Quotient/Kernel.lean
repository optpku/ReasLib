/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Ideal/Quotient/Operations.lean
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Operations on quotients by ideals -/

@[expose] public section

/-- The isomorphism `(A ⧸ ker f) ≃ₐ range f` sends the class of `x : A` to `f x`. -/
@[simp] theorem Ideal.quotientKerEquivRange_mk
    {R A B : Type*} [CommSemiring R] [Ring A] [Semiring B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (x : A) : Ideal.quotientKerEquivRange f x = f x := rfl
