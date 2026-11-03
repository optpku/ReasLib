/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Padic
import StacksCheckRecall

@[expose] public section

universe u

variable {p : ℕ} [Fact p.Prime]
variable {A : Type u} [CommRing A] [Algebra ℤ_[p] A]

/- Example 23.2.3 (07GN): a `ℤ_[p]`-algebra has unique divided powers on `(p)`, with the
coefficient `p ^ n / n !` represented canonically inside `ℤ_[p]` by
`(PadicInt.dividedPowers p).dpow n p`. -/

