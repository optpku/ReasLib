/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Subgradient.Stepsize
public import ReasLib.Optimization.Algorithms.Subgradient.Averaging
public import ReasLib.Analysis.Convex.SubgradientNormBound
public import ReasLib.Optimization.BestValue
import ReasLib.Optimization.Algorithms.Subgradient.Convergence
import ReasLib.Optimization.Algorithms.Subgradient.ProjectedBounds
import ReasLib.Analysis.SpecialFunctions.HarmonicTail
import Mathlib.Analysis.Convex.Jensen

/-!
# Projected subgradient rates with dynamic stepsizes

For bounded selected subgradients and the dynamic stepsize rule, the sum
of squared step lengths is bounded by a harmonic sum. The sum of stepsizes
has a lower bound proportional to a sum of inverse square roots. Together
these estimates bound the weighted objective gap.

At each index `k ≥ 1`, both the best objective value through that index and
the objective at the stepsize-weighted average have gap at most
`(L_f / 2) * (‖x₀ - xStar‖² + 1 + log (k + 1)) / √(k + 1)`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

public section

universe u

open InnerProductSpace (toDualMap)
open ReasLib.Analysis.SpecialFunctions.HarmonicTail
open scoped BigOperators ProjectedSubgradientErgodicNotation

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
variable (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
variable (h_bound : SubgradientNormBoundOn f C)
variable (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C)

/-- With the dynamic rule, the squared stepsize times the squared selected-vector norm is at most
`1 / (n + 1)`. -/
lemma dynamicStepsize_sq_mul_norm_sq_le_inv
    (h_stepsize :
      ∀ n, t n = projectedSubgradientDynamicStepsize h_bound.L_f n (g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)))
    (n : ℕ) :
    (t n) ^ (2 : ℕ) * ‖g n (
      projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex g t x0 n)‖ ^ (2 : ℕ) ≤ 1 / ((n : ℝ) + 1) := by
  by_cases hg0 : g n (
    projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
      h_problem.feasible_convex g t x0 n) = 0
  · -- In the zero-subgradient branch, the numerator vanishes.
    rw [h_stepsize n, hg0, projectedSubgradientDynamicStepsize_zero]
    have hzero : (1 / h_bound.L_f) ^ (2 : ℕ) * ‖(0 : E)‖ ^ (2 : ℕ) = 0 := by
      simp
    have hright : 0 ≤ 1 / ((n : ℝ) + 1) := by
      positivity
    nlinarith [hzero, hright]
  · -- In the nonzero branch, the formula is exact after canceling the norm and the square root.
    have hstep :
        t n = 1 / (‖g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)‖ * Real.sqrt ((n : ℝ) + 1)) := by
      rw [h_stepsize n]
      exact projectedSubgradientDynamicStepsize_of_ne_zero hg0
    have hnorm : ‖g n (
      projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex g t x0 n)‖ ≠ 0 := by
      simpa [norm_eq_zero] using hg0
    have hsqrt : Real.sqrt ((n : ℝ) + 1) ≠ 0 := by
      exact ne_of_gt (Real.sqrt_pos.2 (by positivity))
    calc
      (t n) ^ (2 : ℕ) * ‖g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)‖ ^ (2 : ℕ) =
          (1 / (‖g n (
            projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
              h_problem.feasible_convex g t x0 n)‖ * Real.sqrt ((n : ℝ) + 1))) ^ (2 : ℕ) *
            ‖g n (
              projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
                h_problem.feasible_convex g t x0 n)‖ ^ (2 : ℕ) := by
        rw [hstep]
      _ = 1 / (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
        field_simp [hnorm, hsqrt]
      _ = 1 / ((n : ℝ) + 1) := by
        have hsq :
            Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 := by
          simpa [pow_two] using (Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity))
        rw [hsq]
      _ ≤ 1 / ((n : ℝ) + 1) := by
        exact le_rfl

/-- For admissible selected subgradients with norm bound `L_f`, the dynamic stepsize is at least
`1 / (L_f √(n + 1))`. -/
lemma dynamicStepsize_invSqrt_lower_bound
    (h_subgrad :
      ∀ n,
        toDualMap ℝ E (g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)) ∈ strongDualSubdifferential f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n))
    (h_stepsize :
      ∀ n, t n = projectedSubgradientDynamicStepsize h_bound.L_f n (g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)))
    (n : ℕ) :
    1 / (h_bound.L_f * Real.sqrt ((n : ℝ) + 1)) ≤ t n := by
  by_cases hg0 : g n (
    projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
      h_problem.feasible_convex g t x0 n) = 0
  · -- In the zero branch, compare `1 / (L_f √(n + 1))` with `1 / L_f`.
    rw [h_stepsize n, hg0, projectedSubgradientDynamicStepsize_zero]
    have hsqrt_one_le : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1), hsqrt_nonneg]
    have hden :
        h_bound.L_f ≤ h_bound.L_f * Real.sqrt ((n : ℝ) + 1) := by
      nlinarith [h_bound.L_f_pos, hsqrt_one_le]
    exact one_div_le_one_div_of_le h_bound.L_f_pos hden
  · -- In the nonzero branch, use the subgradient norm bound `‖g_n‖ ≤ L_f`.
    have hstep :
        t n = 1 / (‖g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)‖ * Real.sqrt ((n : ℝ) + 1)) := by
      rw [h_stepsize n]
      exact projectedSubgradientDynamicStepsize_of_ne_zero hg0
    have hgradNorm :
        ‖g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)‖ ≤ h_bound.L_f := by
      simpa using h_bound.norm_le (x := (
        projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)) ((
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n).property) (h_subgrad n)
    have hsqrtPos : 0 < Real.sqrt ((n : ℝ) + 1) := by
      exact Real.sqrt_pos.2 (by positivity)
    have hnormPos : 0 < ‖g n (
      projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex g t x0 n)‖ := by
      exact norm_pos_iff.mpr hg0
    have hden :
        ‖g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)‖ * Real.sqrt ((n : ℝ) + 1) ≤
          h_bound.L_f * Real.sqrt ((n : ℝ) + 1) := by
      exact mul_le_mul_of_nonneg_right hgradNorm hsqrtPos.le
    rw [hstep]
    exact one_div_le_one_div_of_le
      (mul_pos hnormPos hsqrtPos)
      hden

/-- The dynamic stepsizes are strictly positive for admissible selected subgradients with positive
norm bound `L_f`. -/
lemma dynamicStepsize_pos
    (h_subgrad :
      ∀ n,
        toDualMap ℝ E (g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)) ∈ strongDualSubdifferential f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n))
    (h_stepsize :
      ∀ n, t n = projectedSubgradientDynamicStepsize h_bound.L_f n (g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)))
    (n : ℕ) :
    0 < t n := by
  have hlower :=
    dynamicStepsize_invSqrt_lower_bound
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      h_subgrad h_stepsize n
  have hlowerPos : 0 < 1 / (h_bound.L_f * Real.sqrt ((n : ℝ) + 1)) := by
    have hdenPos : 0 < h_bound.L_f * Real.sqrt ((n : ℝ) + 1) := by
      exact mul_pos h_bound.L_f_pos (Real.sqrt_pos.2 (by positivity))
    exact one_div_pos.mpr hdenPos
  exact lt_of_lt_of_le hlowerPos hlower

/-- The sum of the dynamic stepsizes over indices zero through `k` is positive. -/
private lemma dynamicStepsizePrefixSum_pos
    (h_subgrad :
      ∀ n,
        toDualMap ℝ E (g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)) ∈ strongDualSubdifferential f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n))
    (h_stepsize :
      ∀ n, t n = projectedSubgradientDynamicStepsize h_bound.L_f n (g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)))
    (k : ℕ) :
    0 < T[t](k) := by
  exact positive_stepsize_prefix_sum_pos t
    (fun n ↦ dynamicStepsize_pos
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      h_subgrad h_stepsize n) k

/-- The harmonic prefix sum bounds the sum of squared stepsizes times squared selected-vector norms. -/
private lemma dynamicStepsizeNormSqPrefixSum_le_harmonicPrefixSum
    (h_stepsize :
      ∀ n, t n = projectedSubgradientDynamicStepsize h_bound.L_f n (g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)))
    (k : ℕ) :
    Finset.sum (Finset.range (k + 1))
        (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)‖ ^ (2 : ℕ)) ≤
      harmonicPrefixSum k := by
  -- Summing the pointwise estimate produces the exact harmonic normal form.
  simpa [harmonicPrefixSum] using
    (Finset.sum_le_sum fun n _ ↦
      dynamicStepsize_sq_mul_norm_sq_le_inv
        (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
        h_stepsize n)

/-- The inverse-square-root prefix sum is at most `L_f` times the stepsize prefix sum for
admissible selected subgradients under the dynamic rule. -/
private lemma inverseSqrtPrefixSum_le_Lf_mulStepsizePrefixSum
    (h_subgrad :
      ∀ n,
        toDualMap ℝ E (g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)) ∈ strongDualSubdifferential f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n))
    (h_stepsize :
      ∀ n, t n = projectedSubgradientDynamicStepsize h_bound.L_f n (g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)))
    (k : ℕ) :
    inverseSqrtPrefixSum k ≤ h_bound.L_f * T[t](k) := by
  have hterm :
      ∀ n ∈ Finset.range (k + 1),
        1 / Real.sqrt ((n : ℝ) + 1) ≤ h_bound.L_f * t n := by
    intro n hn
    have hlower :=
      dynamicStepsize_invSqrt_lower_bound
        (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
        h_subgrad h_stepsize n
    have hmul := mul_le_mul_of_nonneg_left hlower (le_of_lt h_bound.L_f_pos)
    have hsqrt_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := by
      exact ne_of_gt (Real.sqrt_pos.2 (by positivity))
    calc
      1 / Real.sqrt ((n : ℝ) + 1) =
          h_bound.L_f * (1 / (h_bound.L_f * Real.sqrt ((n : ℝ) + 1))) := by
            field_simp [h_bound.L_f_pos.ne', hsqrt_ne]
      _ ≤ h_bound.L_f * t n := hmul
  -- Summing the pointwise comparison bounds the inverse-square-root prefix sum.
  calc
    inverseSqrtPrefixSum k =
        Finset.sum (Finset.range (k + 1)) (fun n ↦ 1 / Real.sqrt ((n : ℝ) + 1)) := by
          simp [inverseSqrtPrefixSum]
    _ ≤ Finset.sum (Finset.range (k + 1)) (fun n ↦ h_bound.L_f * t n) := by
          exact Finset.sum_le_sum hterm
    _ = h_bound.L_f * T[t](k) := by
          simpa [projected_subgradient_stepsize_prefix_sum] using
            (Finset.mul_sum (Finset.range (k + 1)) (fun n ↦ t n) h_bound.L_f).symm

/-- Dividing the squared initial distance plus the weighted squared selected-vector norms by the
stepsize prefix sum is bounded by `L_f` times the corresponding harmonic ratio. -/
private lemma weightedGapQuotient_le_dynamicPrefixRatio
    (h_subgrad :
      ∀ n,
        toDualMap ℝ E (g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)) ∈ strongDualSubdifferential f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n))
    (h_stepsize :
      ∀ n, t n = projectedSubgradientDynamicStepsize h_bound.L_f n (g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)))
    {xStar : E} (k : ℕ) :
    (‖x0 - xStar‖ ^ (2 : ℕ) +
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n (
            projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
              h_problem.feasible_convex g t x0 n)‖ ^ (2 : ℕ))) / (T[t](k)) ≤
      h_bound.L_f *
        ((‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k) /
          inverseSqrtPrefixSum k) := by
  have hTk_pos :=
    dynamicStepsizePrefixSum_pos
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      h_subgrad h_stepsize k
  have hInvSqrt_le :=
    inverseSqrtPrefixSum_le_Lf_mulStepsizePrefixSum
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      h_subgrad h_stepsize k
  have hInvSqrt_pos : 0 < inverseSqrtPrefixSum k := by
    exact lt_of_lt_of_le (Real.sqrt_pos.2 (by positivity)) (sqrt_le_inverseSqrtPrefixSum k)
  have hNumerator :
      ‖x0 - xStar‖ ^ (2 : ℕ) +
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n (
              projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
                h_problem.feasible_convex g t x0 n)‖ ^ (2 : ℕ)) ≤
        ‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k := by
    have hsum :=
      dynamicStepsizeNormSqPrefixSum_le_harmonicPrefixSum
        (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
        h_stepsize k
    linarith
  have hRightNonneg : 0 ≤ ‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k := by
    have hD_nonneg : 0 ≤ ‖x0 - xStar‖ ^ (2 : ℕ) := by
      positivity
    have hHarm_nonneg : 0 ≤ harmonicPrefixSum k := by
      have hsum_nonneg :
          0 ≤ Finset.sum (Finset.range (k + 1)) (fun n ↦ 1 / (n + 1 : ℝ)) := by
        positivity
      simpa [harmonicPrefixSum] using hsum_nonneg
    exact add_nonneg hD_nonneg hHarm_nonneg
  have hFirstStep :
      (‖x0 - xStar‖ ^ (2 : ℕ) +
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n (
              projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
                h_problem.feasible_convex g t x0 n)‖ ^ (2 : ℕ))) / (T[t](k)) ≤
        (‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k) / (T[t](k)) := by
    rw [div_le_div_iff_of_pos_right hTk_pos]
    exact hNumerator
  have hSecondStep :
      (‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k) / (T[t](k)) ≤
        h_bound.L_f *
          ((‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k) /
            inverseSqrtPrefixSum k) := by
    have hCross :
        (‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k) *
            inverseSqrtPrefixSum k ≤
          (h_bound.L_f * (‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k)) * (T[t](k)) := by
      have hmul := mul_le_mul_of_nonneg_left hInvSqrt_le hRightNonneg
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    have hDiv :
        (‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k) / (T[t](k)) ≤
          (h_bound.L_f * (‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k)) /
            inverseSqrtPrefixSum k := by
      rw [div_le_div_iff₀ hTk_pos hInvSqrt_pos]
      exact hCross
    simpa [mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using hDiv
  exact hFirstStep.trans hSecondStep

/-- For admissible selected subgradients with norm bound `L_f` and dynamic stepsizes, at every
`k ≥ 1` both the running-best and weighted-average objective gaps are bounded by
`(L_f / 2) (‖x0 - xStar‖² + 1 + log(k + 1)) / √(k + 1)` for any minimizer `xStar`. -/
theorem projected_subgradient_best_and_average_value_gap_le_of_dynamic_stepsize
    (h_subgrad :
      ∀ n,
        toDualMap ℝ E (g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)) ∈ strongDualSubdifferential f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n))
    (h_stepsize :
      ∀ n, t n = projectedSubgradientDynamicStepsize h_bound.L_f n (g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)))
    {xStar : E} (hxStar : xStar ∈ XStar) {k : ℕ} (hk : 1 ≤ k) :
    max
        (best_achieved_function_value (fun x : E ↦ (f x).toReal) (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0) k - fOpt)
        ((f (x^[h_problem, g, t, x0](k))).toReal - fOpt) ≤
      (h_bound.L_f / 2) *
        (‖x0 - xStar‖ ^ (2 : ℕ) + 1 + Real.log ((k : ℝ) + 1)) /
          Real.sqrt ((k : ℝ) + 1) := by
  -- Normalize both objective gaps to the same weighted-gap quotient.
  let weightedNormSum : ℝ :=
    Finset.sum (Finset.range (k + 1))
      (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)‖ ^ (2 : ℕ))
  let bestGap : ℝ :=
    best_achieved_function_value (fun x : E ↦ (f x).toReal) (
      projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex g t x0) k - fOpt
  have hTk_pos :=
    dynamicStepsizePrefixSum_pos
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      h_subgrad h_stepsize k
  have hStepsize_nonneg : ∀ n, 0 ≤ t n := by
    intro n
    exact le_of_lt <| dynamicStepsize_pos
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      h_subgrad h_stepsize n
  have hWeightedGap :
      Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f (
        projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)).toReal - fOpt)) ≤
        (1 / 2 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * weightedNormSum := by
    -- The weighted projected-orbit inequality gives the common weighted objective-gap estimate for both branches.
    simpa [weightedNormSum] using
      projected_subgradient_method_weighted_objective_gap_sum_le
        (f := f) (C := C) (XStar := XStar) (fOpt := fOpt) (h_problem := h_problem)
        (g := g) (t := t) (x0 := x0) h_subgrad hStepsize_nonneg hxStar k
  have hBestGapLeWeighted :
      bestGap ≤
        ((1 / 2 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * weightedNormSum) / (T[t](k)) := by
    have hBestSum :
        (T[t](k)) * bestGap ≤
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f (
            projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
              h_problem.feasible_convex g t x0 n)).toReal - fOpt)) := by
      -- Compare the running best gap with each weighted summand and sum the inequalities.
      calc
        (T[t](k)) * bestGap =
            Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * bestGap) := by
              calc
                (T[t](k)) * bestGap =
                    (Finset.sum (Finset.range (k + 1)) fun n ↦ t n) * bestGap := by
                      simp [projected_subgradient_stepsize_prefix_sum]
                _ = Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * bestGap) := by
                      exact Finset.sum_mul (Finset.range (k + 1)) (fun n ↦ t n) bestGap
        _ ≤ Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)).toReal - fOpt)) := by
              refine Finset.sum_le_sum ?_
              intro n hn
              have hbest_le :
                  best_achieved_function_value (fun x : E ↦ (f x).toReal) (
                    projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                      h_problem.feasible_convex g t x0) k ≤ (f (
                    projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                      h_problem.feasible_convex g t x0 n)).toReal :=
                best_achieved_function_value_le_objective_value
                  (fun x : E ↦ (f x).toReal) (
                    projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                      h_problem.feasible_convex g t x0) k n hn
              exact mul_le_mul_of_nonneg_left
                (sub_le_sub_right hbest_le fOpt)
                (hStepsize_nonneg n)
    -- Divide by the positive prefix sum to isolate the best achieved value gap.
    rw [le_div_iff₀ hTk_pos]
    simpa [mul_comm] using hBestSum.trans hWeightedGap
  have hBestCommon :
      best_achieved_function_value (fun x : E ↦ (f x).toReal) (
        projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0) k - fOpt ≤
        (1 / 2 : ℝ) *
          ((‖x0 - xStar‖ ^ (2 : ℕ) + weightedNormSum) / (T[t](k))) := by
    calc
      best_achieved_function_value (fun x : E ↦ (f x).toReal) (
        projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0) k - fOpt = bestGap := by
        rfl
      _ ≤
          ((1 / 2 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * weightedNormSum) / (T[t](k)) :=
          hBestGapLeWeighted
      _ = (1 / 2 : ℝ) * ((‖x0 - xStar‖ ^ (2 : ℕ) + weightedNormSum) / (T[t](k))) := by
          field_simp [hTk_pos.ne']
  have hConvToReal : ConvexOn ℝ (effective_domain f) (fun y : E ↦ (f y).toReal) :=
    convexOn_toReal_of_is_convex_function h_problem.convex (fun z _ ↦ h_problem.ne_bot z)
  have hMemDomain : ∀ n ∈ Finset.range (k + 1), (
    projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
      h_problem.feasible_convex g t x0 n) ∈ effective_domain f := by
    intro n hn
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain (
      projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex g t x0 n).property)
  have hJensenCenter :
      (f (x^[h_problem, g, t, x0](k))).toReal ≤
        (Finset.range (k + 1)).centerMass (fun n ↦ t n) (fun n ↦ (f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)).toReal) := by
    -- Jensen applies to the effective-domain center of mass of the iterates.
    rw [projected_subgradient_stepsize_average_iterate_eq_centerMass
      (h_problem := h_problem) (g := g) (t := t) (x0 := x0) k]
    simpa [Function.comp] using!
      hConvToReal.map_centerMass_le
        (t := Finset.range (k + 1)) (w := fun n ↦ t n) (p := fun n ↦ (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n))
        (fun n _ ↦ hStepsize_nonneg n) hTk_pos hMemDomain
  have hJensen :
      (f (x^[h_problem, g, t, x0](k))).toReal ≤
        (T[t](k))⁻¹ *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (f (
            projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
              h_problem.feasible_convex g t x0 n)).toReal) := by
    -- Expand the center-of-mass output to the normalized weighted sum.
    calc
      (f (x^[h_problem, g, t, x0](k))).toReal ≤
          (Finset.range (k + 1)).centerMass (fun n ↦ t n) (fun n ↦ (f (
            projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
              h_problem.feasible_convex g t x0 n)).toReal) :=
          hJensenCenter
      _ =
          (T[t](k))⁻¹ *
            Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (f (
              projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                h_problem.feasible_convex g t x0 n)).toReal) := by
              simp [Finset.centerMass, projected_subgradient_stepsize_prefix_sum, smul_eq_mul]
  have hWeightedGapAsAverage :
      (f (x^[h_problem, g, t, x0](k))).toReal - fOpt ≤
        ((1 / 2 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * weightedNormSum) / (T[t](k)) := by
    have hSumConst :
        Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * fOpt) = (T[t](k)) * fOpt := by
      calc
        Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * fOpt) =
            (Finset.sum (Finset.range (k + 1)) fun n ↦ t n) * fOpt := by
              exact (Finset.sum_mul (Finset.range (k + 1)) (fun n ↦ t n) fOpt).symm
        _ = (T[t](k)) * fOpt := by
              simp [projected_subgradient_stepsize_prefix_sum]
    have hConstantAverage :
        (T[t](k))⁻¹ * Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * fOpt) = fOpt := by
      calc
        (T[t](k))⁻¹ * Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * fOpt) =
            (T[t](k))⁻¹ * ((T[t](k)) * fOpt) := by
              rw [hSumConst]
        _ = fOpt := by
              field_simp [hTk_pos.ne']
    have hSumSub :
        Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)).toReal) -
            Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * fOpt) =
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f (
            projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
              h_problem.feasible_convex g t x0 n)).toReal - fOpt)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro n hn
      ring
    have hGapRewrite :
        (T[t](k))⁻¹ * Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)).toReal) - fOpt =
          (T[t](k))⁻¹ *
            Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f (
              projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                h_problem.feasible_convex g t x0 n)).toReal - fOpt)) := by
      -- Push the constant `fOpt` through the normalized weighted sum.
      calc
        (T[t](k))⁻¹ * Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)).toReal) - fOpt =
            (T[t](k))⁻¹ * Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (f (
              projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                h_problem.feasible_convex g t x0 n)).toReal) -
              ((T[t](k))⁻¹ * Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * fOpt)) := by
                rw [hConstantAverage]
        _ = (T[t](k))⁻¹ *
              (Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (f (
                projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                  h_problem.feasible_convex g t x0 n)).toReal) -
                Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * fOpt)) := by
                  ring
        _ = (T[t](k))⁻¹ *
              Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f (
                projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                  h_problem.feasible_convex g t x0 n)).toReal - fOpt)) := by
                  rw [hSumSub]
    have hScaledWeighted :
        (T[t](k))⁻¹ *
            Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f (
              projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                h_problem.feasible_convex g t x0 n)).toReal - fOpt)) ≤
          (T[t](k))⁻¹ *
            ((1 / 2 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * weightedNormSum) := by
      exact mul_le_mul_of_nonneg_left hWeightedGap (by positivity)
    -- Rewrite Jensen's right-hand side into the same weighted-gap quotient as the best branch.
    calc
      (f (x^[h_problem, g, t, x0](k))).toReal - fOpt ≤
          (T[t](k))⁻¹ *
            Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (f (
              projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                h_problem.feasible_convex g t x0 n)).toReal) - fOpt := by
              linarith
      _ =
          (T[t](k))⁻¹ *
            Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f (
              projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
                h_problem.feasible_convex g t x0 n)).toReal - fOpt)) := by
              exact hGapRewrite
      _ ≤
          (T[t](k))⁻¹ *
            ((1 / 2 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * weightedNormSum) :=
          hScaledWeighted
      _ =
          ((1 / 2 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * weightedNormSum) / (T[t](k)) := by
              rw [div_eq_mul_inv]
              ring
  have hAverageCommon :
      (f (x^[h_problem, g, t, x0](k))).toReal - fOpt ≤
        (1 / 2 : ℝ) * ((‖x0 - xStar‖ ^ (2 : ℕ) + weightedNormSum) / (T[t](k))) := by
    calc
      (f (x^[h_problem, g, t, x0](k))).toReal - fOpt ≤
          ((1 / 2 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * weightedNormSum) / (T[t](k)) :=
          hWeightedGapAsAverage
      _ = (1 / 2 : ℝ) * ((‖x0 - xStar‖ ^ (2 : ℕ) + weightedNormSum) / (T[t](k))) := by
          field_simp [hTk_pos.ne']
  have hD_nonneg : 0 ≤ ‖x0 - xStar‖ ^ (2 : ℕ) := by
    positivity
  have hCommonQuotient :
      (1 / 2 : ℝ) * ((‖x0 - xStar‖ ^ (2 : ℕ) + weightedNormSum) / (T[t](k))) ≤
        (h_bound.L_f / 2) *
          (‖x0 - xStar‖ ^ (2 : ℕ) + 1 + Real.log ((k : ℝ) + 1)) /
            Real.sqrt ((k : ℝ) + 1) := by
    have hRatioBound :=
      weightedGapQuotient_le_dynamicPrefixRatio
        (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
        h_subgrad h_stepsize (xStar := xStar) k
    have hLogBound :=
      harmonic_prefix_ratio_le_log_bound
        (‖x0 - xStar‖ ^ (2 : ℕ)) hD_nonneg k
    have hLfHalf_nonneg : 0 ≤ h_bound.L_f / 2 := by
      nlinarith [h_bound.L_f_pos]
    -- Apply the logarithmic bound to the harmonic ratio.
    calc
      (1 / 2 : ℝ) * ((‖x0 - xStar‖ ^ (2 : ℕ) + weightedNormSum) / (T[t](k))) ≤
          (1 / 2 : ℝ) *
            (h_bound.L_f *
              ((‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k) /
                inverseSqrtPrefixSum k)) := by
                exact mul_le_mul_of_nonneg_left hRatioBound (by norm_num)
      _ = (h_bound.L_f / 2) *
            ((‖x0 - xStar‖ ^ (2 : ℕ) + harmonicPrefixSum k) /
              inverseSqrtPrefixSum k) := by
              ring
      _ ≤ (h_bound.L_f / 2) *
            ((‖x0 - xStar‖ ^ (2 : ℕ) + 1 + Real.log ((k : ℝ) + 1)) /
              Real.sqrt ((k : ℝ) + 1)) := by
              exact mul_le_mul_of_nonneg_left hLogBound hLfHalf_nonneg
      _ = (h_bound.L_f / 2) *
            (‖x0 - xStar‖ ^ (2 : ℕ) + 1 + Real.log ((k : ℝ) + 1)) /
              Real.sqrt ((k : ℝ) + 1) := by
              ring
  -- Both branches now factor through the same normalized quotient bound.
  exact (max_le_iff.mpr
    ⟨hBestCommon.trans hCommonQuotient, hAverageCommon.trans hCommonQuotient⟩)

-- Proof sketch: apply the combined max estimate from
-- `projected_subgradient_best_and_average_value_gap_le_of_dynamic_stepsize` and use
-- `le_max_left` to extract the first component.
/-- For admissible selected subgradients with norm bound `L_f` and dynamic stepsizes, the best
objective gap through index `k ≥ 1` is at most
`(L_f / 2) (‖x0 - xStar‖² + 1 + log(k + 1)) / √(k + 1)` for any minimizer `xStar`. -/
theorem projected_subgradient_best_value_gap_le_of_dynamic_stepsize
    (h_subgrad :
      ∀ n,
        toDualMap ℝ E (g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)) ∈ strongDualSubdifferential f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n))
    (h_stepsize :
      ∀ n, t n = projectedSubgradientDynamicStepsize h_bound.L_f n (g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)))
    {xStar : E} (hxStar : xStar ∈ XStar) {k : ℕ} (hk : 1 ≤ k) :
    best_achieved_function_value (fun x : E ↦ (f x).toReal) (
      projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex g t x0) k - fOpt ≤
      (h_bound.L_f / 2) *
        (‖x0 - xStar‖ ^ (2 : ℕ) + 1 + Real.log ((k : ℝ) + 1)) /
          Real.sqrt ((k : ℝ) + 1) := by
  -- Project the first component from the combined max estimate.
  exact le_trans
    (le_max_left _ _)
    (projected_subgradient_best_and_average_value_gap_le_of_dynamic_stepsize
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      h_subgrad h_stepsize hxStar hk)

-- Proof sketch: apply the combined max estimate from
-- `projected_subgradient_best_and_average_value_gap_le_of_dynamic_stepsize` and use
-- `le_max_right` to extract the averaged-iterate component.
/-- For admissible selected subgradients with norm bound `L_f` and dynamic stepsizes, the
stepsize-weighted average at `k ≥ 1` has objective gap at most
`(L_f / 2) (‖x0 - xStar‖² + 1 + log(k + 1)) / √(k + 1)` for any minimizer `xStar`. -/
theorem projected_subgradient_average_value_gap_le_of_dynamic_stepsize
    (h_subgrad :
      ∀ n,
        toDualMap ℝ E (g n (
          projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n)) ∈ strongDualSubdifferential f (
          projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex g t x0 n))
    (h_stepsize :
      ∀ n, t n = projectedSubgradientDynamicStepsize h_bound.L_f n (g n (
        projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex g t x0 n)))
    {xStar : E} (hxStar : xStar ∈ XStar) {k : ℕ} (hk : 1 ≤ k) :
    (f (x^[h_problem, g, t, x0](k))).toReal - fOpt ≤
      (h_bound.L_f / 2) *
        (‖x0 - xStar‖ ^ (2 : ℕ) + 1 + Real.log ((k : ℝ) + 1)) /
          Real.sqrt ((k : ℝ) + 1) := by
  -- Project the second component from the combined max estimate.
  exact le_trans
    (le_max_right _ _)
    (projected_subgradient_best_and_average_value_gap_le_of_dynamic_stepsize
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      h_subgrad h_stepsize hxStar hk)
