/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Invariant.Basic
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAction

@[expose] public section

/-!
# Fixed points of a right-factor tensor action

This leaf packages the fixed subalgebra of the scoped right-factor action on
`A ⊗[S] B` and the canonical map into it from the left factor.  These objects
only need a monoid action; hypotheses identifying the fixed points of `B` with
the base `S` belong to invariant-theory companion files.

@stack 0BRG
-/

open scoped TensorProduct Algebra.TensorProduct.RightAction

universe u v w x

namespace Algebra.TensorProduct.RightAction

variable {S : Type u} {A : Type v} {B : Type w} {G : Type x}
variable [CommSemiring S] [Semiring A] [Semiring B]
variable [Algebra S A] [Algebra S B]
variable [Monoid G] [MulSemiringAction G B] [SMulCommClass G S B]

-- Proof strategy: unfold membership in `FixedPoints.subalgebra`, introduce `g : G`, and apply
-- `RightAction.includeLeft_smul`.

-- Proof strategy: unfold `toFixed`; this is the coercion rule for `AlgHom.codRestrict`.

-- Proof strategy: apply `AlgHom.ext` and discharge the pointwise equality with `coe_toFixed`.

-- Proof strategy: ext `a`; rewrite both ideal memberships with `RingHom.mem_ker`, coerce equality
-- in the fixed subalgebra through `Subtype.ext_iff`, and finish with `coe_toFixed`.

/- The fixed subalgebra and codomain-restricted map have explicit data.  Their
`sorryAx` dependencies are confined to the selected action laws and membership proofs. -/

end Algebra.TensorProduct.RightAction
