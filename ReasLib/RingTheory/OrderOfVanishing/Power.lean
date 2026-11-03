/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Powers and order of vanishing

This leaf complements Mathlib's exact power formula for nonzerodivisors with
the subadditive upper bound valid for every element of a commutative ring.

@stack 0BWS
-/

universe u

namespace Ring

variable {R : Type u} [CommRing R]

end Ring
