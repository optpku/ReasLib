/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Multiplicative Submonoid `1 + I`

This leaf defines the multiplicative submonoid formed by the elements that
are congruent to `1` modulo a two-sided ideal.

@stack 04PS
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [Semiring R]

end Ideal
