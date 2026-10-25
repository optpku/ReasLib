/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Real.Pi.Leibniz
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Real

/-- The alternating odd-reciprocal series has conditional sum π/4. -/
lemma hasSum_alternating_inv_odd_pi_div_four_conditional :
    HasSum (fun n : ℕ => (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) (Real.pi / 4)
      (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
  simpa using Real.tendsto_sum_pi_div_four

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

end Real
