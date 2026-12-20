/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.Chebyshev.Lcm
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chebyshev estimates from finite least common multiples

The identity ψ(n) = log(lcm(1,...,n)) converts the estimate at each
integer to an integer power comparison. A single pass verifies every prefix.
The logarithm is evaluated only at the fixed bases of the two comparisons.
-/

open Real Finset

namespace Nat

/-- Compare all partial least common multiples to successive powers of
an integer. The state holds L = lcm(1,...,n) and p = a^n. -/
private def checkPowers (a q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, L, p => decide (L^q ≤ p)
  | k+1, n, L, p =>
    decide (L^q ≤ p) && checkPowers a q k (n+1) ((n+1).lcm L) (p*a)

private theorem le_pow_of_check {a q n k i : ℕ}
    (h : checkPowers a q k n (lcmUpto n) (a^n) = true)
    (hi : n ≤ i) (hi' : i ≤ n + k) : lcmUpto i ^ q ≤ a^i := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = i := by omega
    simpa [checkPowers] using h
  | succ k ih =>
    rw [checkPowers, Bool.and_eq_true, decide_eq_true_eq, ← lcmUpto_succ, ← pow_succ] at h
    rcases hi.eq_or_lt with rfl | hni
    · exact h.1
    · exact ih h.2 hni (by omega)

/-- An exact integer calculation suffices for all real arguments up to k. -/
private theorem psi_bound {a q k : ℕ} {x B : ℝ} (hx : 0 ≤ x) (hx' : x ≤ k)
    (hB : 0 ≤ B) (hq : 0 < q) (ha₀ : 0 < a) (ha : Real.log a ≤ q * B)
    (h : checkPowers a q k 0 1 1 = true) : Chebyshev.psi x ≤ B * x := by
  let i := ⌊x⌋₊
  have hi : i ≤ k := Nat.floor_le_of_le hx'
  have hi' : lcmUpto i ^ q ≤ a ^ i :=
    le_pow_of_check (n := 0) (k := k) (by simpa [lcmUpto] using h) (zero_le _) (by simpa using hi)
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < q by positivity)
  calc
    _ ≤ i * Real.log a := (lcmUpto_pow_le_iff (Nat.cast_pos.mpr ha₀) q i).mp
      (by exact_mod_cast hi')
    _ = Real.log a * i := mul_comm _ _
    _ ≤ q * B * i := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    _ ≤ q * B * x := mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by positivity)
    _ = q * (B * x) := mul_assoc _ _ _

end Nat

namespace Chebyshev

theorem psi_le_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 30) : ψ x ≤ 1.0143 * x := by
  refine Nat.psi_bound (a := 9216) (q := 9) (k := 30) hx (by simpa using hx')
    (by norm_num) (by decide) (by decide) ?_ (by decide +kernel)
  rw [show (9216 : ℕ) = 2 ^ 10 * 3 ^ 2 by decide, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  norm_num
  linarith [log_two_lt_d9, log_three_lt_d9]

set_option maxRecDepth 40000 in
theorem psi_le_medium {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 11723) : ψ x ≤ 1.04 * x := by
  refine Nat.psi_bound (a := 8) (q := 2) (k := 11723) hx (by simpa using hx')
    (by norm_num) (by decide) (by decide) ?_ (by decide +kernel)
  rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.cast_pow, log_pow]
  norm_num
  linarith [log_two_lt_d9]

end Chebyshev
