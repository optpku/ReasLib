module

public import Mathlib.Data.Nat.Fib.Basic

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
