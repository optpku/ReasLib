/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Power maps between roots of unity

The divisibility map `μₙ(R) → μₘ(R)` is obtained by raising a unit to `n / m`.
The map is kept separate from any field- or ramification-specific argument so that tower
comparisons can use it directly.

@stack 0BU7
-/

universe u

namespace rootsOfUnity

variable {R : Type u} [CommMonoid R] {m n k : ℕ}

end rootsOfUnity
