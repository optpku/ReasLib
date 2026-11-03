/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Invariant.FixedPoints

@[expose] public section

/-!
# Exactness of finite-group fixed points

When the order of a finite group is invertible, averaging lifts fixed points across any
surjective equivariant ring homomorphism. This is the ring-level exactness API; quotient-specific
consequences live in `Invariant.Quotient.InvertibleCard`.
@stack 0H36
-/

universe u v w

namespace FixedPoints

variable {G : Type u} [Monoid G]
variable {R : Type v} [Ring R] [MulSemiringAction G R]

-- Proof strategy: the forward implication maps a unit through the fixed-subring subtype.  For the
-- reverse implication, choose an ambient unit with value `x`; each action automorphism fixes its
-- inverse by uniqueness of inverses, so the value and inverse assemble into a unit of the fixed
-- subring.

end FixedPoints

namespace MulSemiringActionHom

variable {G : Type u} [Group G]
variable {A : Type v} {B : Type w} [CommRing A] [CommRing B]
variable [MulSemiringAction G A] [MulSemiringAction G B]

-- Proof strategy: install `Fintype.ofFinite G`, lift a fixed target element along `hφ`, and
-- average its orbit in `A`.  Reindexing the finite sum proves that the average is fixed;
-- equivariance of `φ` sends the sum to `Fintype.card G` copies of the target element, and the
-- inverse supplied by `h_card` cancels that scalar.  Use `Nat.card_eq_fintype_card` to return to
-- the source-facing hypothesis.

end MulSemiringActionHom
