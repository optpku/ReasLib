/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IsGaloisGroup.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Invariant.FixedPoints.Subalgebra
public import ReasLib.RingTheory.Invariant.Quotient

@[expose] public section

/-!
# Quotient-group actions on fixed subalgebras

For nested subgroups `H ≤ H'`, this leaf packages the canonical action of
`H' ⧸ H.subgroupOf H'` on the `H`-fixed subalgebra.  Keeping the action as explicit named data
lets downstream files select it without installing a competing ambient instance.
@stack 0BU6
-/

universe u v w

open scoped Pointwise

namespace FixedPoints

section Semiring

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommSemiring A] [CommSemiring B] [Algebra A B]
variable [Group G] [MulSemiringAction G B] [IsGaloisGroup G A B]

-- Proof strategy: transport Mathlib's canonical `IsGaloisGroup H (B ^ H) B` structure along the
-- group equivalence between `H.subgroupOf H'` and `H`; verify that both actions agree after
-- coercion to the ambient group `G`.

-- Proof strategy: unfold `quotientAction` and use the representative computation rule for
-- `IsGaloisGroup.mulSemiringActionQuotient`; the transported subgroup action evaluates through
-- the coercion `H' → G`.

-- Proof strategy: characterize elements fixed by the quotient action.  Lift each quotient class
-- to `σ : H'`, rewrite its action with `algebraMap_quotientAction_mk`, and identify being fixed by
-- every `σ` with membership in `FixedPoints.subalgebra A B H'`; use
-- `subalgebraAlgebraOfLe h` for the resulting preimage.

end Semiring

section Ideal

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Group G] [MulSemiringAction G B] [IsGaloisGroup G A B]

-- Proof strategy: use quotient induction on `sigma`.  After ideal extensionality, rewrite the
-- quotient action on elements by `algebraMap_quotientAction_mk`; membership in the contraction is
-- preserved because the representative lies in `H'` and `hfix` says `H'` stabilizes `m`.

-- Proof strategy: unfold `Ideal.IsStable` and apply
-- `quotientAction_smul_under_of_le_stabilizer` to every quotient element.

end Ideal

section Domain

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
variable [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]

-- Proof strategy: combine `quotientIsInvariant` with Mathlib's quotient theorem for the finite
-- Galois action `subgroupOfIsGaloisGroup h`; use the representative formula to transport
-- faithfulness and the fixed-point condition to the named quotient action.

end Domain

end FixedPoints
