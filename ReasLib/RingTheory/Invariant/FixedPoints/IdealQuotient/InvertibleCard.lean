/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Invariant.FixedPoints.IdealQuotient
public import ReasLib.RingTheory.Invariant.Quotient.InvertibleCard

@[expose] public section

/-!
# Extended fixed-point ideals when the group order is invertible

For an ideal of a fixed-point subring, Reynolds exactness identifies its contraction after
extension and shows that the canonical map to the fixed points of the ambient quotient is
bijective.

@stack 0H36
-/

universe u v

namespace FixedPoints.Quotient

variable {R : Type u} {G : Type v} [CommRing R] [Group G] [MulSemiringAction G R]
variable [Finite G]

-- Proof strategy: `Ideal.le_comap_map` gives one inclusion.  For the reverse inclusion, send a
-- fixed element of `ideal J` to its class in `FixedPoints.subring R G ⧸ J`; `map_mk` puts this
-- class in the kernel of `map J`.  Apply `kernel_pow J`, compare the coefficient of
-- `Nat.card G - 1` in `(X - C a) ^ Nat.card G = X ^ Nat.card G`, and cancel the image of
-- `Nat.card G`, which is a unit by `FixedPoints.isUnit_iff` and `IsUnit.map`.  The resulting zero
-- class is exactly membership in `J` by `Ideal.Quotient.eq_zero_iff_mem`.

-- Proof strategy: rewrite the source ideal using `comap_ideal_eq_of_isUnit_card J h_card`, then
-- identify `map J` with `Ideal.Quotient.fixedPointsMap (ideal J) (ideal_isStable J)` through
-- `mapOfLE`; conclude with `Ideal.Quotient.FixedPoints.map_injective`.

-- Proof strategy: after the same source-ideal rewrite from
-- `comap_ideal_eq_of_isUnit_card J h_card`, identify `map J` with the generic stable-quotient map
-- and apply `Ideal.Quotient.FixedPoints.map_surjective_of_isUnit_card` to `ideal_isStable J`.

-- Proof strategy: combine `map_injective_of_isUnit_card J h_card` and
-- `map_surjective_of_isUnit_card J h_card`.

end FixedPoints.Quotient
