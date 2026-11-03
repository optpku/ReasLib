/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.NumberTheory.Padics.TameSymbol.ScalarQuotient
import StacksCheckRecall

@[expose] public section

noncomputable section

open scoped nonZeroDivisors Pointwise

variable (p : ℕ) [Fact p.Prime]
variable (l a b : ℕ) (h_ab : a + b = l) (u v : ℤ_[p]ˣ)

/- Example 42.68.20: for `a + b = l`, the periodic determinant of the scalar quotient
with differentials `p ^ b * u` and `p ^ a * v` is the reduction of
`(-1) ^ (a * b) * u ^ a / v ^ b` modulo `p`. -/

