/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localizations of Valuation Rings

@stack 088Y

This leaf owns the canonical domain and valuation-ring structures obtained by
localizing a valuation domain or quotienting it by a prime ideal.
-/

universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

namespace Localization

end Localization

namespace ValuationRing

variable [ValuationRing A]

end ValuationRing

end
