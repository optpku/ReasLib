/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Analyticity of sums of partial fractions

A fixed fraction of the distance to the nearest pole controls every term
by its value at the centre. The estimate is independent of the number of
poles and permits repeated locations, complex coefficients and any fixed
order. It also applies after deleting the terms at a single location.
-/

public section
open Metric Set

namespace Complex

variable {ι : Type*} {c p : ι → ℂ} {z : ℂ} {k : ℕ}

/-- Absolute convergence at one point gives locally uniform convergence on
a disc avoiding all poles with nonzero coefficients. -/
theorem analyticAt_tsum_div_sub_pow (h : Summable fun i ↦ c i / (z - p i) ^ k)
    {r : ℝ} (hr : 0 < r) (hp : ∀ i, c i ≠ 0 → r ≤ ‖z - p i‖) :
    AnalyticAt ℂ (fun w ↦ ∑' i, c i / (w - p i) ^ k) z := by
  have hball (i : ι) (hi : c i ≠ 0) (w : ℂ) (hw : w ∈ ball z (r / 2)) :
      ‖z - p i‖ < 2 * ‖w - p i‖ := by
    rw [mem_ball, dist_comm, dist_eq_norm] at hw
    linarith [norm_sub_le_norm_sub_add_norm_sub z w (p i), hp i hi]
  have hne (i : ι) (hi : c i ≠ 0) (w : ℂ) (hw : w ∈ ball z (r / 2)) : w - p i ≠ 0 :=
    norm_pos_iff.mp (by linarith [norm_nonneg (z - p i), hball i hi w hw])
  suffices DifferentiableOn ℂ (fun w ↦ ∑' i, c i / (w - p i) ^ k) (ball z (r / 2)) from
    this.analyticOnNhd isOpen_ball z (mem_ball_self (by positivity))
  refine differentiableOn_tsum_of_summable_norm (F := fun i w ↦ c i / (w - p i) ^ k)
    (h.norm.mul_left (2 ^ k)) ?_ isOpen_ball ?_
  · intro i
    by_cases hi : c i = 0
    · simp [hi, differentiableOn_const]
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw ↦ pow_ne_zero k (hne i hi w hw)
  · intro i w hw
    by_cases hi : c i = 0
    · simp [hi]
    have hz := hr.trans_le (hp i hi)
    have hw' := norm_pos_iff.mpr (hne i hi w hw)
    simp only [norm_div, norm_pow, ← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm ((2 : ℝ) ^ k),
      mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le (hball i hi w hw).le k) (norm_nonneg _)

end Complex
