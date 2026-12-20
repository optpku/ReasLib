/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Pi.Leibniz
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The Leibniz series for π

The partial sums of the alternating odd reciprocals converge to `π / 4`.
The conditional summation filter records this order of summation.
The absolute values form a divergent series by comparison with the
harmonic series, so Lean's default unconditional `tsum` is zero.
The first two truncations give the strict bounds `4 - 4 / 3 < π` and `π < 4`.

## References

* Terence Tao, *Analysis II*, Chapter 4, Section 4.7.
-/

@[expose] public section

namespace Real

/-- The alternating odd-reciprocal series has conditional sum π/4. -/
lemma hasSum_alternating_inv_odd_pi_div_four_conditional :
    HasSum (fun n : ℕ => (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) (Real.pi / 4)
      (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
  simpa using! Real.tendsto_sum_pi_div_four

/-- The positive odd-reciprocal series is not summable. -/
lemma not_summable_inv_odd :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / (2 * n + 1 : ℝ)) := by
  intro hodd
  have htwoodd : Summable (fun n : ℕ => (2 : ℝ) * ((1 : ℝ) / (2 * n + 1 : ℝ))) :=
    hodd.mul_left 2
  have hharmShift : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le ?_ ?_ htwoodd
    · intro n
      positivity
    · intro n
      have hleDen : (2 * n + 1 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
        have hstep : (2 * n + 1 : ℝ) ≤ 2 * n + 2 := by linarith
        calc
          (2 * n + 1 : ℝ) ≤ 2 * n + 2 := hstep
          _ = 2 * ((n + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]
            ring
      have hA : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by positivity
      have hB : (0 : ℝ) < (2 * n + 1 : ℝ) := by positivity
      have hdiv : (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) ≤ (1 : ℝ) / (2 * n + 1 : ℝ) :=
        (one_div_le_one_div hA hB).2 hleDen
      have hmul :
          (2 : ℝ) * ((1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) ≤
            (2 : ℝ) * ((1 : ℝ) / (2 * n + 1 : ℝ)) := by
        gcongr
      have hrewrite :
          (1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
            (2 : ℝ) * ((1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) := by
        have h1 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [h1]
      calc
        (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
            = (2 : ℝ) * ((1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) := hrewrite
        _ ≤ (2 : ℝ) * ((1 : ℝ) / (2 * n + 1 : ℝ)) := hmul
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 1).1 hharmShift
  exact Real.not_summable_one_div_natCast hharm

/-- The alternating odd-reciprocal series is not unconditionally summable. -/
lemma not_summable_alternating_inv_odd :
    ¬ Summable (fun n : ℕ => (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) := by
  intro hsum
  have habs : Summable (fun n : ℕ => |(((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))|) :=
    hsum.abs
  have hodd : Summable (fun n : ℕ => (1 : ℝ) / (2 * n + 1 : ℝ)) := by
    refine habs.congr ?_
    intro n
    have hden : (0 : ℝ) < (2 * n + 1 : ℝ) := by positivity
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden]
  exact not_summable_inv_odd hodd

/-- Four times the conditional sum of the alternating odd-reciprocal series is π. -/
theorem pi_eq_four_mul_conditional_tsum_alternating_inv_odd :
    π = 4 * (∑'[SummationFilter.conditional ℕ] n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) := by
  rw [hasSum_alternating_inv_odd_pi_div_four_conditional.tsum_eq]
  ring

/-- The default unconditional `tsum` of the alternating odd-reciprocal series is zero. -/
theorem tsum_alternating_inv_odd_eq_zero :
    (∑' n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) = 0 :=
  tsum_eq_zero_of_not_summable not_summable_alternating_inv_odd

/-- Four times the unconditional sum of the alternating odd reciprocals is zero. -/
private lemma four_mul_tsum_alternating_inv_odd_eq_zero :
    4 * (∑' n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) = 0 := by
  rw [tsum_alternating_inv_odd_eq_zero, mul_zero]

/-- Identifying π with four times the default unconditional sum would force π to vanish. -/
private lemma pi_eq_zero_of_eq_four_mul_tsum_alternating_inv_odd
    (h : π = 4 * (∑' n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ))) : π = 0 :=
  h.trans four_mul_tsum_alternating_inv_odd_eq_zero

/-- The second truncation of the Leibniz expansion of π is strictly below π. -/
private lemma four_sub_four_div_three_lt_pi : 4 - 4 / 3 < π :=
  lt_trans (by norm_num : (4 - 4 / 3 : ℝ) < 3) pi_gt_three

/-- The first two truncations of the Leibniz expansion give strict bounds for π. -/
private lemma leibniz_pi_bounds : 4 - 4 / 3 < π ∧ π < 4 :=
  ⟨four_sub_four_div_three_lt_pi, pi_lt_four⟩

/-- Since π is nonzero, it differs from four times the default unconditional sum. -/
private lemma pi_ne_four_mul_tsum_alternating_inv_odd :
    π ≠ 4 * (∑' n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) :=
  fun h => pi_ne_zero (pi_eq_zero_of_eq_four_mul_tsum_alternating_inv_odd h)

/-- The conjunction of the default-sum Leibniz identity and the two numerical bounds for π is false. -/
private lemma not_leibniz_pi_and_bounds_of_unconditional_tsum :
    ¬ (π = 4 * (∑' n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) ∧ 4 - 4 / 3 < π ∧ π < 4) :=
  fun h => pi_ne_four_mul_tsum_alternating_inv_odd h.1

/-- The default-sum equality and the numerical bounds for π together imply a contradiction. -/
private lemma false_of_unconditional_leibniz_pi_and_bounds
    (hmain : π = 4 * (∑' n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)))
    (hbounds : 4 - 4 / 3 < π ∧ π < 4) : False :=
  not_leibniz_pi_and_bounds_of_unconditional_tsum ⟨hmain, hbounds⟩

/-- The conditional Leibniz series evaluates to π/4, and `4 - 4 / 3 < π < 4`. -/
theorem pi_eq_four_mul_conditional_tsum_alternating_inv_odd_and_bounds :
    π = 4 * (∑'[SummationFilter.conditional ℕ] n : ℕ, (-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) ∧
      4 - 4 / 3 < π ∧ π < 4 :=
  ⟨pi_eq_four_mul_conditional_tsum_alternating_inv_odd, leibniz_pi_bounds⟩

end Real
