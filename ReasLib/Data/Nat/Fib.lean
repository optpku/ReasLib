/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Fib.Basic

/-!
# The shifted Fibonacci sequence

`Nat.fibSucc k` is the Fibonacci number at index `k + 1`, so its
first two values are both one. For `k ≥ 1`, the recurrence expresses
the value at `k + 1` as the sum of the values at `k` and `k - 1`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 2.
-/

@[expose] public section

namespace Nat

/-- The successor-indexed Fibonacci sequence `k ↦ Nat.fib (k + 1)` starts with two ones
at indices `0` and `1`. -/
abbrev fibSucc (k : ℕ) : ℕ :=
  fib (k + 1)

/-- The shifted Fibonacci value at index `k` is the Fibonacci value at index `k + 1`. -/
@[simp] theorem fibSucc_eq_fib_add_one (k : ℕ) :
    fibSucc k = fib (k + 1) :=
  rfl

/-- For every `k ≥ 1`, the shifted Fibonacci value at `k + 1` is the sum of its values
at `k` and `k - 1`. -/
theorem fibSucc_recurrence (k : ℕ) (hk : 1 ≤ k) :
    fibSucc (k + 1) = fibSucc k + fibSucc (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    change fib ((m + 1) + 2) = fib ((m + 1) + 1) + fib (m + 1)
    exact (fib_add_two (n := m + 1)).trans (Nat.add_comm _ _)

end Nat

end
