/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic

@[expose] public section

/-!
# Ramification of Discrete Valuation Ring Extensions

The ramification index is a convenient extension-level interface over
`Ideal.ramificationIdx` on the target maximal ideal. This module also records the
weakly unramified predicate and its computational ideal-theoretic API.

@stack 09E4
-/

universe u v

open Ideal IsLocalRing

namespace IsExtensionOfDiscreteValuationRings

section

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
variable [IsDomain A] [IsDiscreteValuationRing A] [IsDomain B] [IsDiscreteValuationRing B]

/-- The ramification index of an extension of discrete valuation rings. -/
@[stacks 09E4 "ramification index"]
noncomputable def ramificationIndex [IsExtensionOfDiscreteValuationRings A B] : ℕ :=
  (maximalIdeal B).ramificationIdx A

-- Proof strategy: unfold `ramificationIndex`; it is definitionally Mathlib's one-ideal
-- `Ideal.ramificationIdx` at the target maximal ideal.

/-- An extension of discrete valuation rings is weakly unramified when its ramification index is
one. -/
@[stacks 09E4 "weakly unramified DVR extension"]
class WeaklyUnramified [IsExtensionOfDiscreteValuationRings A B] : Prop where
  /-- The ramification index of a weakly unramified extension is one. -/
  ramificationIndex_eq_one : ramificationIndex A B = 1

-- Proof strategy: project `WeaklyUnramified.ramificationIndex_eq_one` in one direction and use
-- the class constructor with the displayed equality in the other.

-- Proof strategy: compose `weaklyUnramified_iff_ramificationIndex_eq_one` with
-- `ramificationIndex_eq_ramificationIdx`.

-- Proof strategy: the local-hom field puts the mapped source maximal ideal below
-- `maximalIdeal B`, while algebra-map injectivity makes it nonzero. Classify this nonzero proper
-- ideal with `IsDiscreteValuationRing.idealOrderIsoENat`; finiteness of its order gives
-- `n : ℕ`, and `idealOrderIsoENat_symm_apply_coe` identifies it with `maximalIdeal B ^ n`.

-- Proof strategy: rewrite with `ramificationIndex_eq_ramificationIdx` and
-- `Ideal.ramificationIdx_def`; replace the mapped ideal by `hpow`, then use the DVR formula for
-- the length of the quotient by `maximalIdeal B ^ n`.

-- Proof strategy: if `e = 0`, then `hpow` makes the mapped source maximal ideal equal to `⊤`.
-- This contradicts the local-hom inclusion of that image in the proper ideal `maximalIdeal B`.

-- Proof strategy: choose the exponent from `mapped_maximalIdeal_eq_pow_maximalIdeal`, identify it
-- with `ramificationIndex_eq_of_map_maximalIdeal_eq_pow`, and use
-- `map_maximalIdeal_pow_exponent_pos`; uniqueness follows by applying the ramification-index
-- equality to either power description.

-- Proof strategy: obtain a maximal-ideal power description, identify its exponent with the
-- ramification index, and apply `map_maximalIdeal_pow_exponent_pos`.

-- Proof strategy: combine `weaklyUnramified_iff_ramificationIndex_eq_one` with
-- `ramificationIndex_eq_iff A B 1` and simplify `maximalIdeal B ^ 1` and positivity of `1`.

namespace WeaklyUnramified

-- Proof strategy: take the forward implication of
-- `weaklyUnramified_iff_map_maximalIdeal A B` using the ambient class instance.

end WeaklyUnramified

end

end IsExtensionOfDiscreteValuationRings
