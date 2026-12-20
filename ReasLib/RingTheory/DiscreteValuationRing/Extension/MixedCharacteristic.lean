/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.CharP.MixedCharZero
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Ramification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Mixed-characteristic discrete valuation rings

This leaf owns the canonical localized-integer map `ℤ_(p) → A` attached to a mixed-characteristic
DVR and defines its absolute ramification index through the standard DVR-extension invariant.

@stack 09EK
-/

@[expose] public section

open Ideal IsLocalRing IsExtensionOfDiscreteValuationRings

universe u

namespace IsLocalRing

-- Proof strategy: apply `IsLocalization.self`; every element of
-- `(maximalIdeal A).primeCompl` is a unit by `IsLocalRing.notMem_maximalIdeal`.

end IsLocalRing

namespace DVR.MixedCharacteristic

/-- The principal prime ideal `(p)` of `ℤ`. -/
@[stacks 09EK "integer prime ideal"]
abbrev integerPrimeIdeal (p : ℕ) : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)

-- Proof strategy: in the forward direction, use `MixedCharZero.toCharZero` for the fraction field
-- and `MixedCharZero.reduce_to_maximal_ideal` to move the characteristic-`p` quotient to the unique
-- maximal ideal, hence to `ResidueField A`.  Conversely, pull `CharZero` back along
-- `algebraMap A (FractionRing A)` and use `maximalIdeal A` as the proper quotient witnessing
-- `MixedCharZero A p`.

-- Proof strategy: apply `Ideal.span_singleton_prime`; `Fact.out : p.Prime` gives both
-- `(p : ℤ) ≠ 0` and primality through `Int.prime_iff_natAbs_prime`.

-- Proof strategy: use
-- `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain` for the Dedekind domain
-- `ℤ`; nonzeroness of `integerPrimeIdeal p` follows from `Fact.out : p.Prime`.

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable (p : ℕ) [Fact p.Prime] [MixedCharZero A p]

-- Proof strategy: obtain `CharP (ResidueField A) p` from the mixed-characteristic criterion and
-- extensionalize on `z : ℤ`.  Membership in the comap is vanishing of `z` in the residue field;
-- `CharP.intCast_eq_zero_iff` identifies this with divisibility by `p`, which is membership in
-- `Ideal.span {(p : ℤ)}`.

-- Proof strategy: unfold the explicit composite `integerPrimeLocalizationMap`.  The localized map
-- is local by `Localization.isLocalHom_localRingHom`, and the terminal localization equivalence is
-- local because it reflects units.  For injectivity, compose injectivity of
-- `Localization.algEquiv` with `IsLocalization.map_injective_of_injective'`, using
-- `MixedCharZero.toCharZero` for injectivity of `Int.castRingHom A`.  These are exactly the two
-- fields of `IsExtensionOfDiscreteValuationRings`.

end DVR.MixedCharacteristic
