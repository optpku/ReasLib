/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Data.ENat.Monoid

/-!
# Elementary extended-natural order bridges

These small lemmas package the exact successor and predecessor shapes that
arise in depth and dimension estimates.  They are thin companions to
Mathlib's general `ENat.le_sub_of_add_le_right` API.
-/

@[expose] public section

namespace ENat

/-- A successor lower bound on an extended natural yields the predecessor lower bound. -/
@[stacks 00N0 "extended-natural predecessor bound", stacks 00NG "extended-natural predecessor bound"]
theorem coe_le_sub_one_of_succ_le {a : ℕ} {b : ℕ∞}
    (h : ((a + 1 : ℕ) : ℕ∞) ≤ b) :
    (a : ℕ∞) ≤ b - 1 := by
  exact ENat.le_sub_of_add_le_right ENat.one_ne_top (by simpa using h)

/-- Adding one to an extended natural is always at least one. -/
@[stacks 00N0 "extended-natural unit lower bound"]
theorem one_le_add_one (a : ℕ∞) : (1 : ℕ∞) ≤ a + 1 := by
  simpa [add_comm] using (le_self_add : (1 : ℕ∞) ≤ 1 + a)

end ENat
