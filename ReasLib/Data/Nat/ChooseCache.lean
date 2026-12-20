/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.SplitIfs

/-!
# Computing binomial coefficients with cached factorials

The factorial recurrence and the initial value of one certify a finite
factorial table. Within the cache bound, `Nat.cachedChoose` uses the factorial
quotient when the lower argument is at most the upper argument and returns
zero otherwise. Beyond that bound it uses `Nat.fast_choose`. A valid table
makes the cached evaluator agree with `Nat.fast_choose` for all arguments.
-/

@[expose] public section

namespace Nat

/-- A finite factorial cache is certified by its defining recurrence: `f 0 = 1` and
`f (m + 1) = (m + 1) * f m` for every `m < N`. -/
def FactorialCacheValid (f : ℕ → ℕ) (N : ℕ) : Prop :=
  f 0 = 1 ∧ ∀ m : Fin N, f (m.val + 1) = (m.val + 1) * f m

/-- Decide cache validity by checking the base value and each recurrence equality. -/
instance instDecidableFactorialCacheValid (f : ℕ → ℕ) (N : ℕ) :
    Decidable (FactorialCacheValid f N) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A valid factorial cache agrees with factorial at every index up to and including `N`. -/
theorem FactorialCacheValid.eq_factorial {f : ℕ → ℕ} {N : ℕ} (h : FactorialCacheValid f N)
    {m : ℕ} (hm : m ≤ N) : f m = Nat.factorial m := by
  induction m with
  | zero => exact h.1
  | succ m ih =>
    rw [h.2 ⟨m, by omega⟩, Nat.factorial_succ, ih (by omega)]

/-- For `n ≤ N`, use the cached factorial quotient when `k ≤ n` and return zero otherwise.
Beyond the cached region, fall back to `Nat.fast_choose`. -/
def cachedChoose (f : ℕ → ℕ) (N n k : ℕ) : ℕ :=
  if n ≤ N then if k ≤ n then f n / (f k * f (n - k)) else 0
  else Nat.fast_choose n k

/-- A valid factorial cache makes the cached evaluator agree with `Nat.fast_choose`
for every pair of arguments, including beyond the cached region. -/
theorem cachedChoose_eq_fast_choose {f : ℕ → ℕ} {N : ℕ} (h : FactorialCacheValid f N)
    (n k : ℕ) : cachedChoose f N n k = Nat.fast_choose n k := by
  unfold cachedChoose
  split_ifs with hn hk
  · rw [h.eq_factorial hn, h.eq_factorial (hk.trans hn),
      h.eq_factorial ((Nat.sub_le n k).trans hn),
      ← Nat.choose_eq_factorial_div_factorial hk, Nat.choose_eq_fast_choose]
  · rw [← Nat.choose_eq_fast_choose, Nat.choose_eq_zero_of_lt (by omega)]
  · rfl

end Nat
