/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Inclusions between fixed subalgebras

This leaf packages the contravariant map on fixed subalgebras induced by an inclusion of
acting subgroups.  The construction is independent of a particular field or integral-closure
argument and is therefore useful throughout invariant theory.
@stack 0BU6
-/

universe u v w

namespace FixedPoints

section Action

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommSemiring A] [CommSemiring B] [Algebra A B]
variable [Group G] [MulSemiringAction G B] [SMulCommClass G A B]

/-- The ambient action is invariant over its fixed subalgebra. -/
@[stacks 0BU6 "fixed subalgebra ambient invariant structure"]
instance subalgebra_isInvariant :
    Algebra.IsInvariant (FixedPoints.subalgebra A B G) B G where
  isInvariant b hb := ⟨⟨b, hb⟩, rfl⟩

end Action

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommSemiring A] [CommSemiring B] [Algebra A B]
variable [Group G] [MulSemiringAction G B] [SMulCommClass G A B]

-- Proof strategy: take an `H'`-fixed element and an element `g : H`; apply its fixedness to
-- `h g.2 : g.1 ∈ H'`.  The carrier and scalar structures of both fixed subalgebras are inherited
-- from `B`, so subtype extensionality closes the inclusion.

-- Proof strategy: unfold `subalgebraAlgebraOfLe`; the algebra map of the resulting
-- `RingHom.toAlgebra` is the displayed `Subalgebra.inclusion`.

-- Proof strategy: rewrite the named algebra map with
-- `algebraMap_subalgebraAlgebraOfLe`; both ideals are contractions of `m`, so membership
-- extensionality and `Ideal.mem_comap` identify the lower contraction with the contraction of the
-- upper one.

-- Proof strategy: rewrite the intermediate algebra map with
-- `algebraMap_subalgebraAlgebraOfLe` and verify the scalar-tower algebra-map identity after
-- coercion to `B`; all maps are canonical subtype inclusions.

-- Proof strategy: with the three displayed inclusion algebras installed, use
-- `IsScalarTower.of_algebraMap_eq'`; rewrite each algebra map by
-- `algebraMap_subalgebraAlgebraOfLe` and prove equality by subtype extensionality.

section Ring

variable {R : Type u} {S : Type v} {Γ : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [Group Γ] [MulSemiringAction Γ S] [SMulCommClass Γ R S]

-- Proof strategy: transport `FixedPoints.subring_isIntegral` across the equality of the
-- fixed-subalgebra and fixed-subring carriers.  Equivalently, reuse the same finite-orbit monic
-- polynomial over the fixed subalgebra and map its coefficients through the canonical inclusion.

end Ring

end FixedPoints
