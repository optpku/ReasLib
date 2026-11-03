/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Invariant.FixedPoints
public import ReasLib.RingTheory.Invariant.FixedPoints.Subalgebra
public import ReasLib.RingTheory.Invariant.Prime

@[expose] public section

/-!
# Prime fibers of fixed subalgebras

This leaf specializes finite invariant prime-fiber uniqueness to a fixed subalgebra and to an
extension between nested fixed subalgebras.  The results depend only on finite subgroup actions;
normality and Galois-faithfulness assumptions belong to stronger downstream applications.
@stack 0BU6
-/

open scoped Pointwise

universe u v w

namespace FixedPoints

section Subring

variable {B : Type v} {G : Type w}
variable [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

-- Proof strategy: specialize
-- `Algebra.IsInvariant.primesOver_under_eq_singleton_of_isStable` to the canonical invariant
-- extension `FixedPoints.subring B G → B` and the supplied stability hypothesis.

end Subring

section Subalgebra

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Group G] [MulSemiringAction G B] [SMulCommClass G A B]

section StableAction

variable {H : Type w} [Group H] [Finite H] [MulSemiringAction H B] [SMulCommClass H A B]

-- Proof strategy: apply the generic invariant prime-fiber singleton theorem using
-- `FixedPoints.subalgebra_isInvariant`; the fixed-subalgebra algebra map is the ambient subtype
-- inclusion, so its contraction is definitionally the displayed `under`.

end StableAction

end Subalgebra

section SubalgebraFacade

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Group G] [MulSemiringAction G B] [SMulCommClass G A B]

-- Proof strategy: convert `hfix` to stability of `m` under the restricted `H`-action with
-- `Ideal.isStable_subgroup_iff_le_stabilizer`, then apply
-- `primesOver_under_eq_singleton_of_isStable_subalgebra`.

-- Proof strategy: take a prime of `B ^ H` over the `H'`-fixed contraction and lift it to a prime
-- of `B` using integrality of `B / B ^ H`.  Its contraction to `B ^ H'` is the displayed one, so
-- `primesOver_under_eq_singleton H' m hfix` forces the lift to be `m`; contract back to `B ^ H`.

end SubalgebraFacade

end FixedPoints
