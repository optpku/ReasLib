/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace Real

/-- The centered logarithm-series term equals the negative power of one minus its argument
divided by its degree. -/
private lemma logSeries_term_rewrite_center_one (x : ℝ) (n : ℕ) :
    ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1) =
      -((1 - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  let d : ℝ := ((n + 1 : ℕ) : ℝ)
  let p : ℝ := (x - 1) ^ (n + 1)
  have hbase : (1 - x) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * p := by
    dsimp [p]
    have hsub : 1 - x = (-1 : ℝ) * (x - 1) := by ring
    rw [hsub, mul_pow]
  calc
    ((-1 : ℝ) ^ n / d) * p = (((-1 : ℝ) ^ n) * p) / d := by ring
    _ = ((-((-1 : ℝ) ^ (n + 1))) * p) / d := by
      congr 1
      simp [pow_succ]
    _ = -(((-1 : ℝ) ^ (n + 1) * p) / d) := by ring
    _ = -((1 - x) ^ (n + 1) / d) := by rw [hbase]
    _ = -((1 - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by rfl

/-- On the interval `(0, 2)`, the logarithm equals its power series centered at one,
and this series is summable. -/
lemma log_eq_tsum_center_one_and_summable
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    (Real.log x = ∑' n : ℕ,
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) ∧
    Summable (fun n : ℕ =>
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) := by
  rcases hx with ⟨hx0, hx2⟩
  let u : ℝ := 1 - x
  have hu_abs : |u| < 1 := by
    have hu_left : -1 < u := by
      dsimp [u]
      linarith
    have hu_right : u < 1 := by
      dsimp [u]
      linarith
    exact (abs_lt).2 ⟨hu_left, hu_right⟩
  have hHasSum := Real.hasSum_pow_div_log_of_abs_lt_one hu_abs
  have hHasSumNeg : HasSum (fun n : ℕ => -(u ^ (n + 1) / ((n : ℝ) + 1))) (Real.log (1 - u)) := by
    simpa using hHasSum.mul_left (-1 : ℝ)
  have hHasSumCenter :
      HasSum (fun n : ℕ =>
        ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) * (x - 1) ^ (n + 1)) (Real.log (1 - u)) := by
    refine hHasSumNeg.congr_fun ?_
    intro n
    dsimp [u]
    simpa [Nat.cast_add, Nat.cast_one] using
      logSeries_term_rewrite_center_one x n
  have hHasSumCenter' :
      HasSum (fun n : ℕ =>
        ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) * (x - 1) ^ (n + 1)) (Real.log x) := by
    simpa [u] using hHasSumCenter
  refine ⟨?_, ?_⟩
  · simpa [Nat.cast_add, Nat.cast_one] using hHasSumCenter'.tsum_eq.symm
  · simpa [Nat.cast_add, Nat.cast_one] using hHasSumCenter'.summable

/-- The logarithm power series centered at one is not summable when the distance from one
exceeds one. -/
lemma not_summable_logSeries_of_one_lt_abs_sub_one
    {x : ℝ} (hx : 1 < |x - 1|) :
    ¬Summable (fun n : ℕ =>
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) := by
  let f : ℕ → ℝ := fun n =>
    ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)
  intro hs
  have hsNorm : Summable (fun n : ℕ => ‖f n‖) := by
    simpa only [Real.norm_eq_abs] using hs.abs
  have hle : ∀ n : ℕ, (1 / ((n + 1 : ℕ) : ℝ)) ≤ ‖f n‖ := by
    intro n
    have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hden : (1 / ((n + 1 : ℕ) : ℝ)) = (1 / |((n + 1 : ℕ) : ℝ)|) := by
      rw [abs_of_pos hd]
    have hpow : (1 : ℝ) ≤ |x - 1| ^ (n + 1) := by
      have hbase : (1 : ℝ) ≤ |x - 1| := le_of_lt hx
      have hpow' :=
        pow_le_pow_left₀ (a := (1 : ℝ)) (b := |x - 1|) (by positivity) hbase (n + 1)
      simpa using hpow'
    have hAbsTerm :
        |(((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))| =
          (1 / |((n + 1 : ℕ) : ℝ)|) * |x - 1| ^ (n + 1) := by
      calc
        |(((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))|
            = |(-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)| * |(x - 1) ^ (n + 1)| := by
                rw [abs_mul]
        _ = (|(-1 : ℝ)| ^ n / |((n + 1 : ℕ) : ℝ)|) * |x - 1| ^ (n + 1) := by
                rw [abs_div, abs_pow, abs_pow]
        _ = (1 / |((n + 1 : ℕ) : ℝ)|) * |x - 1| ^ (n + 1) := by
                have h1 : |(-1 : ℝ)| ^ n = 1 := by simp
                rw [h1]
    have hnorm_eq :
        ‖f n‖ = |(((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))| := by
      dsimp [f]
    calc
      (1 / ((n + 1 : ℕ) : ℝ)) = (1 / |((n + 1 : ℕ) : ℝ)|) := hden
      _ = (1 / |((n + 1 : ℕ) : ℝ)|) * 1 := by ring
      _ ≤ (1 / |((n + 1 : ℕ) : ℝ)|) * |x - 1| ^ (n + 1) := by
            have hnonneg : 0 ≤ (1 / |((n + 1 : ℕ) : ℝ)|) := by positivity
            exact mul_le_mul_of_nonneg_left hpow hnonneg
      _ = |(((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))| := by
            rw [hAbsTerm]
      _ = ‖f n‖ := by
            exact hnorm_eq.symm
  have hsHarmShift : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun n : ℕ => by positivity)
      hle
      hsNorm
  have hsHarm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff 1).1 (by
      simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using hsHarmShift)
  exact Real.not_summable_one_div_natCast hsHarm

end Real
