/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A power approximation for binomial coefficients

For fixed `k ≥ 1`, `Nat.choose_sub_pow_div_factorial_bound` bounds the absolute
difference between `n.choose k` and `n^k / k!` by a constant times `n^(k - 1)`,
uniformly for natural `n`. The estimate follows by bounding the difference
between the descending factorial and the corresponding power before dividing by
`k!`.
-/

public section

namespace Nat

/-- For fixed `k + 1`, the gap between `n^(k + 1)` and the
descending factorial `n.descFactorial (k + 1)` is `O(n^k)`. -/
private theorem pow_sub_descFactorial_succ_bound :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (n : ℝ) ^ (k + 1) - n.descFactorial (k + 1) ≤ C * (n : ℝ) ^ k := by
  intro k
  induction k with
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      intro n
      -- Proof comment: in degree `1`, the descending factorial is exactly `n`, so the gap
      -- vanishes.
      simp
  | succ k ih =>
      rcases ih with ⟨C, hC_nonneg, hC⟩
      refine ⟨C + (k + 1), add_nonneg hC_nonneg (by positivity), ?_⟩
      intro n
      by_cases hn : n ≤ k + 1
      · have hdesc_zero : n.descFactorial (k + 2) = 0 := by
          exact Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt hn (Nat.lt_succ_self _))
        -- Proof comment: below the truncation threshold the descending factorial vanishes, so the
        -- remaining power is controlled by the crude bound `n ≤ k + 1`.
        calc
          (n : ℝ) ^ (k + 2) - n.descFactorial (k + 2) = (n : ℝ) ^ (k + 2) := by
            rw [hdesc_zero, Nat.cast_zero, sub_zero]
          _ = (n : ℝ) * (n : ℝ) ^ (k + 1) := by rw [_root_.pow_succ']
          _ ≤ (k + 1 : ℝ) * (n : ℝ) ^ (k + 1) := by
                gcongr
                exact_mod_cast hn
          _ ≤ (C + (k + 1)) * (n : ℝ) ^ (k + 1) := by
                have hpow_nonneg : 0 ≤ (n : ℝ) ^ (k + 1) := by positivity
                nlinarith
      · have hnk : k + 1 ≤ n := le_of_lt (lt_of_not_ge hn)
        have hdesc_le : (n.descFactorial (k + 1) : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
          exact_mod_cast Nat.descFactorial_le_pow n (k + 1)
        -- Proof comment: above the truncation threshold, factor off the last descending term and
        -- reuse the induction hypothesis on the remaining degree.
        calc
          (n : ℝ) ^ (k + 2) - n.descFactorial (k + 2)
              = (n : ℝ) * ((n : ℝ) ^ (k + 1) - n.descFactorial (k + 1)) +
                  (k + 1 : ℝ) * n.descFactorial (k + 1) := by
                    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hnk, _root_.pow_succ',
                      Nat.cast_add, Nat.cast_one]
                    ring
          _ ≤ (n : ℝ) * (C * (n : ℝ) ^ k) + (k + 1 : ℝ) * (n : ℝ) ^ (k + 1) := by
                have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
                have hk_nonneg : 0 ≤ (k + 1 : ℝ) := by positivity
                have hfirst :
                    (n : ℝ) * ((n : ℝ) ^ (k + 1) - n.descFactorial (k + 1)) ≤
                      (n : ℝ) * (C * (n : ℝ) ^ k) := by
                  exact mul_le_mul_of_nonneg_left (hC n) hn_nonneg
                have hsecond :
                    (k + 1 : ℝ) * n.descFactorial (k + 1) ≤
                      (k + 1 : ℝ) * (n : ℝ) ^ (k + 1) := by
                  exact mul_le_mul_of_nonneg_left hdesc_le hk_nonneg
                nlinarith
          _ = (C + (k + 1)) * (n : ℝ) ^ (k + 1) := by
                ring_nf

/-- `n.choose k` differs from `n^k / k!` by `O(n^(k - 1))`. -/
theorem choose_sub_pow_div_factorial_bound {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(n.choose k : ℝ) - (n : ℝ) ^ k / (Nat.factorial k : ℝ)| ≤
        C * (n : ℝ) ^ (k - 1) := by
  rcases pow_sub_descFactorial_succ_bound (k - 1) with ⟨C, hC_nonneg, hC⟩
  refine ⟨C / (Nat.factorial k : ℝ), div_nonneg hC_nonneg (by positivity), ?_⟩
  intro n
  have hfac_pos : 0 < (Nat.factorial k : ℝ) := by positivity
  have hfac_nonneg : 0 ≤ (Nat.factorial k : ℝ) := hfac_pos.le
  have hchoose :
      (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (Nat.factorial k : ℝ) := by
    rw [Nat.choose_eq_descFactorial_div_factorial,
      Nat.cast_div (Nat.factorial_dvd_descFactorial n k) (by exact_mod_cast Nat.factorial_ne_zero k)]
  have hdesc_le : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hgap :
      (n : ℝ) ^ k - n.descFactorial k ≤ C * (n : ℝ) ^ (k - 1) := by
    have hk_eq : (k - 1) + 1 = k := by omega
    simpa [hk_eq] using hC n
  have hnonpos :
      ((n.descFactorial k : ℝ) - (n : ℝ) ^ k) / (Nat.factorial k : ℝ) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdesc_le) hfac_nonneg
  -- Proof comment: rewrite `choose` through the descending factorial, note that the difference
  -- has a fixed sign, and divide the previously established gap estimate by `k!`.
  calc
    |(n.choose k : ℝ) - (n : ℝ) ^ k / (Nat.factorial k : ℝ)|
        = |((n.descFactorial k : ℝ) - (n : ℝ) ^ k) / (Nat.factorial k : ℝ)| := by
            rw [hchoose]
            ring_nf
    _ = ((n : ℝ) ^ k - n.descFactorial k) / (Nat.factorial k : ℝ) := by
          rw [abs_of_nonpos hnonpos]
          ring
    _ ≤ (C * (n : ℝ) ^ (k - 1)) / (Nat.factorial k : ℝ) := by
          exact div_le_div_of_nonneg_right hgap hfac_nonneg
    _ = (C / (Nat.factorial k : ℝ)) * (n : ℝ) ^ (k - 1) := by
          field_simp [hfac_pos.ne']

end Nat
