/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Galois.IntegralClosure.FixedPoints.ResidueField
public import ReasLib.FieldTheory.Galois.IntegralClosure.Tame
public import ReasLib.RingTheory.Ideal.Inertia
public import ReasLib.RingTheory.Invariant.FixedPoints.ResidueField

@[expose] public section

/-!
# Ramification in fixed-subalgebra towers

The numerical branch data of a fixed-subalgebra tower is controlled by intersections with the
ambient inertia subgroup.  The source-facing wild/tame specializations are kept as thin corollaries
of this subgroup-level owner.
@stack 0BU6
-/

universe u v w

namespace integralClosure.FixedPoints.Ramification

open Ideal IsLocalRing
open scoped Pointwise

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
variable {L : Type w} [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  [FiniteDimensional K L] [IsGalois K L]

-- Proof strategy: apply the Galois branch formula for ramification in the nested fixed-field
-- tower.  The relative inertia groups are `H ⊓ inertia` and `H' ⊓ inertia`; the hypothesis
-- `wildInertia ≤ H` removes the inseparable residue contribution, so the valuation ramification
-- index is exactly their relative subgroup index.  Transport the field statement through the two
-- fixed-subalgebra integral-closure identifications.

namespace Wild

-- Proof strategy: specialize `ramificationIdx_eq_inertiaRelIndex_of_wild_le` to the lower subgroup
-- `wildInertia`.  Rewrite the two intersections using `wildInertia_le_inertia` and `hI`; identify
-- the resulting relative index with the cardinality of the quotient
-- `inertia / wildInertia`, namely `Ideal.tameInertia`.

-- Proof strategy: use the residue extension attached to the quotient between `H'` and wild
-- inertia.  Its inseparable kernel is controlled by wild inertia; `hP` kills that kernel, while
-- `hD` supplies the decomposition-group action.  Apply the invariant residue normality theorem
-- and the wild-inertia separability criterion from `integralClosure.Tame`.

-- Proof strategy: the subgroup interval from wild inertia to `H' ≤ inertia` is totally ramified,
-- so its residue extension has degree one.  Combine `residue_isSeparable` with the fact that the
-- quotient action is contained in inertia, then use injectivity of a field algebra map and the
-- resulting one-dimensionality to prove bijectivity of the named residue map.

-- Proof strategy: rewrite the ramification index with `ramificationIdx_eq_tameCard`.  Transport
-- residue characteristic from the upper fixed-subalgebra branch to the ambient branch and apply
-- `integralClosure.Tame.tameInertiaCard_coprime_ringChar` at the prime `q`.

-- Proof strategy: split on whether the upper residue-field characteristic is zero.  In the
-- nonzero case, use primality of the characteristic to install the corresponding `CharP`
-- instance and apply `ramificationIdx_coprime_of_charP`.

-- Proof strategy: factor the base-to-wild branch through the decomposition fixed subalgebra.
-- The base-to-decomposition step is etale and has ramification index one; apply
-- `ramificationIdx_eq_tameCard` to the decomposition-to-wild step and use multiplicativity of
-- ramification indices in the resulting scalar tower.

-- Proof strategy: factor through the decomposition-fixed contraction.  The first residue map is
-- bijective by `integralClosure.FixedPoints.ResidueField.baseMap_bijective`, while the second is
-- separable by `residue_isSeparable` with `H'` equal to the decomposition group; transport
-- separability across the resulting residue-field scalar tower.

-- Proof strategy: rewrite the base ramification index with
-- `base_ramificationIdx_eq_tameCard`; use `integralClosure.Tame.ringChar_eq_base` and
-- `tameInertiaCard_coprime_ringChar` to obtain coprimality with the supplied prime
-- characteristic.

-- Proof strategy: split on the base residue characteristic.  The zero case is the left disjunct;
-- otherwise use that a field's positive characteristic is prime, install its `CharP` instance,
-- and apply `base_ramificationIdx_coprime_of_charP`.

end Wild

end integralClosure.FixedPoints.Ramification
