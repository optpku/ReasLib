/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Basic
public import ReasLib.RingTheory.AbsolutelyIntegrallyClosed

@[expose] public section

/-!
# Localizations of absolutely integrally closed rings

The explicit theorem supports arbitrary models of a localization. The instance is
reserved for Mathlib's canonical `Localization` type.

@stack 0DCN
-/

universe u v

namespace IsAbsolutelyIntegrallyClosed

-- Proof strategy: clear denominators with `IsLocalization.scaleRoots_commonDenom_mem_lifts`,
-- recover a monic lift using `Polynomial.lifts_and_natDegree_eq_and_monic`, split it over `A`,
-- and undo `Polynomial.scaleRoots` by the localized denominator unit.

-- Proof strategy: instantiate `of_isLocalization` with Mathlib's canonical `Localization`
-- model and its `IsLocalization` instance.

end IsAbsolutelyIntegrallyClosed
