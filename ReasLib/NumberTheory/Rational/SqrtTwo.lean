/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Bounds.Defs

/-!
# The missing rational supremum at the square root of two

The rational numbers whose squares are less than two form a nonempty,
bounded set with no least upper bound in the rationals. Density of the
rationals in the reals forces any candidate for the least upper bound to
equal the real square root of two, which is irrational.

The module also proves directly from this irrationality that no rational
number has square two.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I* (2025), Section 1.1.
-/

public section

namespace Rat

/-- The rational numbers whose square is strictly less than two have no least upper bound
in `ℚ`. -/
theorem no_lub_sq_lt_two :
    ¬ ∃ q : ℚ, IsLUB {x : ℚ | x * x < (2 : ℚ)} q := by
  classical
  intro h
  rcases h with ⟨q, hq⟩
  let S : Set ℚ := {x : ℚ | x * x < (2 : ℚ)}
  have h_upper : ∀ ⦃x : ℚ⦄, x ∈ S → x ≤ q := by
    intro x hx
    exact hq.1 hx
  have h_least : ∀ ⦃b : ℚ⦄, b ∈ upperBounds S → q ≤ b := by
    intro b hb
    exact hq.2 hb
  have h_one_mem : (1 : ℚ) ∈ S := by
    change (1 : ℚ) * 1 < 2
    norm_num
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (h_upper h_one_mem)
  have hmem_lt_sqrt :
      ∀ {x : ℚ}, x ∈ S → (x : ℝ) < Real.sqrt 2 := by
    intro x hx
    have hx' : (x : ℝ) ^ 2 < (2 : ℝ) := by
      have hx'' : (x : ℝ) * (x : ℝ) < (2 : ℝ) := by exact_mod_cast hx
      simpa [pow_two] using hx''
    have hx_sq : (x : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      simpa [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))] using hx'
    have h_abs : |(x : ℝ)| < Real.sqrt 2 := by
      have h_abs' := (sq_lt_sq.mp hx_sq)
      have h_abs_sqrt : |Real.sqrt 2| = Real.sqrt 2 :=
        abs_of_nonneg (Real.sqrt_nonneg _)
      simpa [h_abs_sqrt] using h_abs'
    exact (abs_lt.mp h_abs).2
  by_cases hlt : (q : ℝ) < Real.sqrt 2
  · obtain ⟨r, hqr, hrlt⟩ := exists_rat_btwn hlt
    have hr_pos : 0 < (r : ℝ) := lt_trans (by exact_mod_cast hq_pos) hqr
    have hr_sq : (r : ℝ) ^ 2 < (2 : ℝ) := by
      have hr_sq' : (r : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
        have hr_abs : |(r : ℝ)| < |Real.sqrt 2| := by
          have hr_abs_r : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (le_of_lt hr_pos)
          have hs_abs : |Real.sqrt 2| = Real.sqrt 2 :=
            abs_of_nonneg (Real.sqrt_nonneg _)
          simpa [hr_abs_r, hs_abs] using hrlt
        exact (sq_lt_sq.mpr hr_abs)
      have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
        have : 0 ≤ (2 : ℝ) := by norm_num
        simp
      simpa [hsqrt_sq] using hr_sq'
    have hr_mem : r ∈ S := by
      have hr_mul : (r : ℝ) * (r : ℝ) < (2 : ℝ) := by simpa [pow_two] using hr_sq
      have hr_rat : r * r < (2 : ℚ) := by exact_mod_cast hr_mul
      simpa [S] using hr_rat
    have hr_le_q : r ≤ q := h_upper hr_mem
    have hqr' : q < r := by exact_mod_cast hqr
    exact (not_lt_of_ge hr_le_q) hqr'
  · have hge : Real.sqrt 2 ≤ (q : ℝ) := le_of_not_gt hlt
    rcases lt_or_eq_of_le hge with hgt | hEq
    · obtain ⟨r, hr_gt, hr_lt_q⟩ := exists_rat_btwn hgt
      have hr_upper : r ∈ upperBounds S := by
        intro x hx
        have hx_lt : (x : ℝ) < r := lt_trans (hmem_lt_sqrt hx) hr_gt
        exact le_of_lt (by exact_mod_cast hx_lt)
      have hq_le_r : q ≤ r := h_least hr_upper
      have hr_lt_q' : r < q := by exact_mod_cast hr_lt_q
      exact (not_lt_of_ge hq_le_r) hr_lt_q'
    · exact (irrational_sqrt_two.ne_rat q) (by simp [hEq.symm])

/-- No rational number has square equal to `2`. -/
theorem not_exists_mul_self_eq_two : ¬ ∃ x : ℚ, x * x = (2 : ℚ) := by
  intro h
  rcases h with ⟨q, hq⟩
  have hsq_real : (q : ℝ) * (q : ℝ) = (2 : ℝ) := by exact_mod_cast hq
  have hsq_abs : Real.sqrt 2 = |(q : ℝ)| := by
    have hsq_pow : (q : ℝ) ^ 2 = (2 : ℝ) := by simpa [pow_two] using hsq_real
    have hsq_rt : Real.sqrt 2 = Real.sqrt ((q : ℝ) ^ 2) := by simp [hsq_pow]
    simpa [Real.sqrt_sq_eq_abs] using hsq_rt
  exact (irrational_sqrt_two.ne_rat (|q|)) (by simpa [Rat.cast_abs] using hsq_abs)

end Rat
