/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DividedPowers.Padic
public import ReasLib.RingTheory.DividedPowers.Extension.Criteria
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Extending the canonical divided powers on `(p) ⊂ ℤ_[p]`

The coefficient of `a ^ n` is kept as the canonical element
`(PadicInt.dividedPowers p).dpow n p` of `ℤ_[p]`. After embedding into `ℚ_[p]` it is
`p ^ n / n !`; writing `Ring.inverse (n !)` inside `ℤ_[p]` would be incorrect when `p ∣ n !`.
-/

@[expose] public section

universe u

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]
variable {A : Type u} [CommRing A] [Algebra ℤ_[p] A]

end PadicInt
