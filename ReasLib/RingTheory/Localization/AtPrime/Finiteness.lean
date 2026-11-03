/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite denominator clearing at a prime localization

This leaf turns Mathlib's finite common-multiple theorem for a localization
into the equality form naturally used for localization at a prime ideal.
It introduces no chosen denominator or numerator data.
-/

@[expose] public section

universe u v

namespace Localization.AtPrime

variable {R : Type u} [CommSemiring R]

end Localization.AtPrime
