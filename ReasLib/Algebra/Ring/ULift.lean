/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Counterexamples/TensorProduct.lean
-/

module

public import Mathlib.Algebra.Ring.ULift

/-! # The domain property under a universe lift -/

@[expose] public section

universe u v

instance ULift.isDomain {R : Type u} [Semiring R] [IsDomain R] : IsDomain (ULift.{v, u} R) :=
  ULift.ringEquiv.toMulEquiv.isDomain
