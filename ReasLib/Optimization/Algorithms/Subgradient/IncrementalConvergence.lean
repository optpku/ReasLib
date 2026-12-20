/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.HalfSquaredDiameter
public import ReasLib.Optimization.Algorithms.Subgradient.IncrementalBounds
public import ReasLib.Optimization.BestValue
import ReasLib.Analysis.SpecialFunctions.HarmonicTail
import ReasLib.Optimization.Algorithms.Subgradient.Convergence
import ReasLib.Optimization.Algorithms.Subgradient.FundamentalInequality

/-!
# Convergence of incremental projected subgradient

Summing the distance inequality over an interval of outer iterations bounds
the step-size-weighted objective gaps by an initial distance term and a
quadratic step-size error. The resulting running-best objective values converge
to the optimum when the ratio of cumulative squared step sizes to cumulative
step sizes tends to zero. A half squared diameter bound on the feasible set
also gives an explicit inverse-square-root rate for the prescribed schedule.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

public section

universe u

open InnerProductSpace (toDualMap)

noncomputable section

namespace IncrementalProjectedSubgradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ}
variable {fi : Fin m → E → EReal} {C XStar : Set E} {fOpt Θ : ℝ}
variable [h_problem : IsConstrainedConvexProblem (finite_sum_objective fi) C XStar fOpt]
variable (h_incremental : IncrementalProjectedSubgradientAssumptions fi C)
variable (g : ℕ → C → Fin m → E) (t : ℕ → ℝ) (x0 : C)

/-- The sum of positive stepsizes over an inclusive interval is positive. -/
private lemma interval_sum_pos
    {t : ℕ → ℝ} (h_stepsize_pos : ∀ n, 0 < t n) (a q : ℕ) :
    0 < Finset.sum (Finset.Icc a (a + q)) (fun n ↦ t n) := by
  exact Finset.sum_pos (fun n _ ↦ h_stepsize_pos n) ⟨a, by simp⟩

include h_problem h_incremental

/-- For positive stepsizes and an optimal comparison point, the weighted objective
gaps on `[a, a + q]` plus the terminal half squared distance are bounded by the
initial half squared distance and the sum of quadratic step errors. -/
theorem weighted_gap_sum_le
    (h_subgrad :
      ∀ k (i : Fin m),
        let outer := incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k
        let stage := incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k outer i
        toDualMap ℝ E (g k stage i) ∈ strongDualSubdifferential (fi i) stage)
    (h_stepsize_pos : ∀ n, 0 < t n)
    {xStar : E} (hxStar : xStar ∈ XStar)
    (a q : ℕ) :
    Finset.sum (Finset.Icc a (a + q))
        (fun n ↦ t n * (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 n)).toReal - fOpt)) +
        (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 (a + q + 1)) - xStar‖ ^ (2 : ℕ) ≤
      (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 a) - xStar‖ ^ (2 : ℕ) +
        (1 / 2 : ℝ) *
          Finset.sum (Finset.Icc a (a + q))
            (fun n ↦ (t n) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) := by
  induction q with
  | zero =>
      have hstep :=
        fundamental_inequality
          (h_problem := h_problem) (h_incremental := h_incremental)
          (g := g) (t := t) (x0 := x0) h_subgrad h_stepsize_pos hxStar a
      have hbase :
          t a * (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 a)).toReal - fOpt) +
              (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g x0 (a + 1)) - xStar‖ ^ (2 : ℕ) ≤
            (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 a) - xStar‖ ^ (2 : ℕ) +
              (1 / 2 : ℝ) *
                ((t a) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) := by
        -- Halving the one-step inequality puts it into the textbook weighted-gap form.
        nlinarith
      simpa using hbase
  | succ q ih =>
      have hstep :=
        fundamental_inequality
          (h_problem := h_problem) (h_incremental := h_incremental)
          (g := g) (t := t) (x0 := x0) h_subgrad h_stepsize_pos hxStar (a + q + 1)
      have hstep' :
          t (a + q + 1) * (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 (a + q + 1))).toReal - fOpt) +
              (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g x0 (a + q + 2)) - xStar‖ ^ (2 : ℕ) ≤
            (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 (a + q + 1)) - xStar‖ ^ (2 : ℕ) +
              (1 / 2 : ℝ) *
                ((t (a + q + 1)) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) := by
        -- The next single step contributes one more weighted gap term and one more quadratic
        -- remainder term.
        nlinarith
      have hIcc :
          Finset.Icc a (a + q + 1) = insert (a + q + 1) (Finset.Icc a (a + q)) := by
        ext n
        simp [Finset.mem_Icc]
        omega
      calc
        Finset.sum (Finset.Icc a (a + q + 1))
            (fun n ↦ t n * (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 n)).toReal - fOpt)) +
            (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 (a + q + 2)) - xStar‖ ^ (2 : ℕ)
            =
          Finset.sum (Finset.Icc a (a + q))
              (fun n ↦ t n * (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g x0 n)).toReal - fOpt)) +
            (t (a + q + 1) * (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 (a + q + 1))).toReal - fOpt) +
              (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g x0 (a + q + 2)) - xStar‖ ^ (2 : ℕ)) := by
              rw [hIcc, Finset.sum_insert]
              · ring
              · simp
        _ ≤ (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 a) - xStar‖ ^ (2 : ℕ) +
            ((1 / 2 : ℝ) *
                Finset.sum (Finset.Icc a (a + q))
                  (fun n ↦ (t n) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) +
              (1 / 2 : ℝ) *
                ((t (a + q + 1)) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) *
                  h_incremental.L ^ (2 : ℕ))) := by
              nlinarith [ih, hstep']
        _ =
          (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 a) - xStar‖ ^ (2 : ℕ) +
            (1 / 2 : ℝ) *
              Finset.sum (Finset.Icc a (a + q + 1))
                (fun n ↦ (t n) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) := by
              rw [hIcc, Finset.sum_insert]
              · ring
              · simp

/-- For positive stepsizes and an optimal comparison point, the running-best gap
through `a + q` is bounded by the initial half squared distance and quadratic
step errors, divided by the sum of stepsizes on `[a, a + q]`. -/
theorem best_gap_le_interval_ratio
    (h_subgrad :
      ∀ k (i : Fin m),
        let outer := incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k
        let stage := incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k outer i
        toDualMap ℝ E (g k stage i) ∈ strongDualSubdifferential (fi i) stage)
    (h_stepsize_pos : ∀ n, 0 < t n)
    {xStar : E} (hxStar : xStar ∈ XStar)
    (a q : ℕ) :
    best_achieved_function_value
        (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
        (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) (a + q) - fOpt ≤
      (((1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 a) - xStar‖ ^ (2 : ℕ)) /
          Finset.sum (Finset.Icc a (a + q)) (fun n ↦ t n)) +
        ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) *
          (Finset.sum (Finset.Icc a (a + q)) (fun n ↦ (t n) ^ (2 : ℕ)) /
            Finset.sum (Finset.Icc a (a + q)) (fun n ↦ t n))) := by
  let interval : Finset ℕ := Finset.Icc a (a + q)
  let S : ℝ := Finset.sum interval (fun n ↦ t n)
  let bestGap : ℝ :=
    best_achieved_function_value
      (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
      (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) (a + q) - fOpt
  have hS_pos : 0 < S := by
    -- The interval denominator is strictly positive because every stepsize is positive.
    simpa [S, interval] using
      interval_sum_pos
        (t := t) h_stepsize_pos a q
  have hS_best :
      Finset.sum interval (fun n ↦ t n * bestGap) = S * bestGap := by
    symm
    dsimp [S, interval]
    exact Finset.sum_mul _ _ _
  have hbest_sum_le :
      S * bestGap ≤
        Finset.sum interval (fun n ↦ t n * (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 n)).toReal - fOpt)) := by
    -- Compare the running best with each objective value in the interval and sum the inequalities.
    rw [← hS_best]
    refine Finset.sum_le_sum ?_
    intro n hn
    have hn_range : n ∈ Finset.range (a + q + 1) := by
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
    have hbest_le :
        best_achieved_function_value
            (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
            (fun j ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 j)) (a + q) ≤
          ((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 n)).toReal :=
      best_achieved_function_value_le_objective_value
        (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
        (fun j ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 j)) (a + q) n hn_range
    exact
      mul_le_mul_of_nonneg_left
        (sub_le_sub_right hbest_le fOpt)
        (le_of_lt (h_stepsize_pos n))
  have hweighted :=
    weighted_gap_sum_le
      (h_problem := h_problem) (h_incremental := h_incremental)
      (g := g) (t := t) (x0 := x0) h_subgrad h_stepsize_pos hxStar a q
  have hrest_nonneg :
      0 ≤ (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 (a + q + 1)) - xStar‖ ^ (2 : ℕ) := by
    positivity
  have hmain :
      S * bestGap ≤
        (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 a) - xStar‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) *
            Finset.sum interval
              (fun n ↦ (t n) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) := by
    -- Drop the nonnegative terminal remainder after comparing the running best with the interval.
    nlinarith [hbest_sum_le, hweighted, hrest_nonneg]
  have hquad_eq :
      (1 / 2 : ℝ) *
          Finset.sum interval
            (fun n ↦ (t n) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) =
        ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) *
          Finset.sum interval (fun n ↦ (t n) ^ (2 : ℕ))) := by
    -- Pull the constant quadratic coefficient out of the interval sum.
    calc
      (1 / 2 : ℝ) *
          Finset.sum interval
            (fun n ↦ (t n) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ))
          =
        (1 / 2 : ℝ) *
          Finset.sum interval
            (fun n ↦ ((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) * (t n) ^ (2 : ℕ)) := by
            refine congrArg ((1 / 2 : ℝ) * ·) ?_
            refine Finset.sum_congr rfl ?_
            intro n hn
            ring
      _ = (1 / 2 : ℝ) *
            (((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) *
              Finset.sum interval (fun n ↦ (t n) ^ (2 : ℕ))) := by
            rw [← Finset.mul_sum]
      _ =
        ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) *
          Finset.sum interval (fun n ↦ (t n) ^ (2 : ℕ))) := by
            ring
  have hdiv :
      bestGap ≤
        (((1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 a) - xStar‖ ^ (2 : ℕ) +
            ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) *
              Finset.sum interval (fun n ↦ (t n) ^ (2 : ℕ)))) / S) := by
    rw [le_div_iff₀ hS_pos]
    have hmain' := hmain
    rw [hquad_eq] at hmain'
    simpa [bestGap, S, interval, mul_comm, mul_left_comm, mul_assoc] using hmain'
  calc
    best_achieved_function_value
        (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
        (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) (a + q) - fOpt = bestGap := by
      rfl
    _ ≤
        (((1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 a) - xStar‖ ^ (2 : ℕ) +
            ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) *
              Finset.sum interval (fun n ↦ (t n) ^ (2 : ℕ)))) / S) := hdiv
    _ =
        (((1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 a) - xStar‖ ^ (2 : ℕ)) / S) +
          ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) *
            (Finset.sum interval (fun n ↦ (t n) ^ (2 : ℕ)) / S)) := by
            field_simp [hS_pos.ne']
    _ =
        (((1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 a) - xStar‖ ^ (2 : ℕ)) /
            Finset.sum (Finset.Icc a (a + q)) (fun n ↦ t n)) +
          ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) *
            (Finset.sum (Finset.Icc a (a + q)) (fun n ↦ (t n) ^ (2 : ℕ)) /
              Finset.sum (Finset.Icc a (a + q)) (fun n ↦ t n))) := by
            simp [S, interval]

omit h_incremental in
/-- The running-best objective gap along the feasible outer iterates is nonnegative. -/
private lemma best_gap_nonneg
    (k : ℕ) :
    0 ≤
      best_achieved_function_value
          (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
          (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k - fOpt := by
  have hbest_lower :
      fOpt ≤
        best_achieved_function_value
          (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
          (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k := by
    unfold best_achieved_function_value
    apply Finset.le_min'
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    simpa using
      h_problem.objective_gap_nonneg ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 n)).property
  linarith

/-- With positive stepsizes, if the ratio of inclusive squared-stepsize sums to
stepsize sums tends to zero, the best objective gap among the first `k + 1`
outer iterates tends to zero. -/
theorem best_gap_tendsto_zero
    (h_subgrad :
      ∀ k (i : Fin m),
        let outer := incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k
        let stage := incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k outer i
        toDualMap ℝ E (g k stage i) ∈ strongDualSubdifferential (fi i) stage)
    (h_stepsize_pos : ∀ n, 0 < t n)
    (h_ratio :
      Filter.Tendsto
        (fun k ↦
          (Finset.sum (Finset.range (k + 1)) fun n ↦ (t n) ^ (2 : ℕ)) /
            Finset.sum (Finset.range (k + 1)) fun n ↦ t n)
        Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦
        best_achieved_function_value
            (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
            (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k -
          fOpt)
      Filter.atTop (nhds 0) := by
  rcases h_problem.optimal_set_nonempty with ⟨xStar, hxStar⟩
  let S : ℕ → ℝ := fun k ↦ Finset.sum (Finset.range (k + 1)) (fun n ↦ t n)
  let Q : ℕ → ℝ := fun k ↦ Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ))
  let bestGap : ℕ → ℝ :=
    fun k ↦
      best_achieved_function_value
          (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
          (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k - fOpt
  have hS_atTop :
      Filter.Tendsto S Filter.atTop Filter.atTop :=
    projected_stepsize_prefix_sum_tendsto_atTop_of_ratio_tendsto_zero
      (t := t) h_stepsize_pos h_ratio
  have hbest_nonneg : ∀ k, 0 ≤ bestGap k := by
    intro k
    -- Every feasible iterate has aggregate value at least `fOpt`, so the running best gap is
    -- nonnegative.
    simpa [bestGap] using
      best_gap_nonneg
        (h_problem := h_problem) (g := g) (t := t) (x0 := x0) k
  have hfirst_tendsto :
      Filter.Tendsto
        (fun k ↦ ((1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ (2 : ℕ)) / S k)
        Filter.atTop (nhds 0) :=
    hS_atTop.const_div_atTop ((1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ (2 : ℕ))
  have hsecond_tendsto :
      Filter.Tendsto
        (fun k ↦ (((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) * (Q k / S k))
        Filter.atTop (nhds 0) := by
    have hratio' : Filter.Tendsto (fun k ↦ Q k / S k) Filter.atTop (nhds 0) := by
      simpa [Q, S] using h_ratio
    simpa using
      hratio'.const_mul ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2))
  have hupper_tendsto :
      Filter.Tendsto
        (fun k ↦
          (((1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ (2 : ℕ)) / S k) +
            ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) * (Q k / S k)))
        Filter.atTop (nhds 0) := by
    simpa using hfirst_tendsto.add hsecond_tendsto
  have hIcc_zero : ∀ k : ℕ, Finset.Icc 0 k = Finset.range (k + 1) := by
    intro k
    ext n
    constructor
    · intro hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
    · intro hn
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le n, Nat.le_of_lt_succ (Finset.mem_range.mp hn)⟩
  refine squeeze_zero hbest_nonneg ?_ hupper_tendsto
  intro k
  simpa [bestGap, S, Q, hIcc_zero, incremental_projected_subgradient_method_zero]
    using
      best_gap_le_interval_ratio
        (h_problem := h_problem) (h_incremental := h_incremental)
        (g := g) (t := t) (x0 := x0) h_subgrad h_stepsize_pos hxStar 0 k

/-- With positive stepsizes, if the ratio of inclusive squared-stepsize sums to
stepsize sums tends to zero, the best objective value among the first `k + 1`
outer iterates tends to the optimal value `fOpt`. -/
theorem best_value_tendsto
    (h_subgrad :
      ∀ k (i : Fin m),
        let outer := incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k
        let stage := incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k outer i
        toDualMap ℝ E (g k stage i) ∈ strongDualSubdifferential (fi i) stage)
    (h_stepsize_pos : ∀ n, 0 < t n)
    (h_ratio :
      Filter.Tendsto
        (fun k ↦
          (Finset.sum (Finset.range (k + 1)) fun n ↦ (t n) ^ (2 : ℕ)) /
            Finset.sum (Finset.range (k + 1)) fun n ↦ t n)
        Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦
        best_achieved_function_value
            (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
            (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k)
      Filter.atTop (nhds fOpt) := by
  -- Add back the constant `fOpt` to the already proved gap convergence statement.
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    (best_gap_tendsto_zero
      (h_problem := h_problem) (h_incremental := h_incremental)
      (g := g) (t := t) (x0 := x0) h_subgrad h_stepsize_pos h_ratio).const_add fOpt

/-- If `Θ` bounds half the squared diameter of the feasible set and the stepsizes are
`√Θ / (L m √(n + 1))` with `m > 0`, the best objective gap through step `k ≥ 2`
is at most `2 (2 + log 3) m L √Θ / √(k + 2)`. -/
theorem best_gap_le_of_sqrt_stepsize
    (hm : 0 < m)
    (h_subgrad :
      ∀ k (i : Fin m),
        let outer := incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k
        let stage := incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k outer i
        toDualMap ℝ E (g k stage i) ∈ strongDualSubdifferential (fi i) stage)
    (hΘ : C.HasHalfSquaredDiameterBound Θ)
    (h_stepsize :
      ∀ n,
        t n = Real.sqrt Θ /
          (h_incremental.L * (m : ℝ) * Real.sqrt ((n : ℝ) + 1)))
    {k : ℕ} (hk : 2 ≤ k) :
    best_achieved_function_value
        (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
        (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k -
      fOpt ≤
      (2 * (2 + Real.log 3)) * (m : ℝ) * h_incremental.L * Real.sqrt Θ /
        Real.sqrt ((k : ℝ) + 2) := by
  rcases h_problem.optimal_set_nonempty with ⟨xStar, hxStar⟩
  have hxStar_data : xStar ∈ C ∧ IsMinOn (finite_sum_objective fi) C xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hxStarC : xStar ∈ C := hxStar_data.1
  have hΘ_nonneg : 0 ≤ Θ := by
    have hself := hΘ.bound x0.property x0.property
    nlinarith [hself]
  let tail : Finset ℕ := Finset.Icc (k / 2) k
  let bestGap : ℝ :=
    best_achieved_function_value
        (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
        (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k - fOpt
  have hbest_nonneg : 0 ≤ bestGap := by
    -- The running best remains above `fOpt` along the whole trajectory.
    simpa [bestGap] using
      best_gap_nonneg
        (h_problem := h_problem) (g := g) (t := t) (x0 := x0) k
  by_cases hTheta_zero : Θ = 0
  · have hdist0 : (1 / 2 : ℝ) * ‖(x0 : E) - xStar‖ ^ (2 : ℕ) ≤ 0 := by
      simpa [hTheta_zero] using hΘ.bound x0.property hxStarC
    have hnorm0 : ‖(x0 : E) - xStar‖ = 0 := by
      nlinarith [hdist0, sq_nonneg ‖(x0 : E) - xStar‖]
    have hx0_eq : (x0 : E) = xStar := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hbest_le_opt :
        best_achieved_function_value
            (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
            (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k ≤ fOpt := by
      -- The initial iterate already equals an optimal point.
      calc
        best_achieved_function_value
            (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
            (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k ≤
          ((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 0)).toReal := by
            exact
              best_achieved_function_value_le_objective_value
                (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
                (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                    h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k 0 (by simp)
        _ = ((finite_sum_objective fi) (x0 : E)).toReal := by
            rw [incremental_projected_subgradient_method_zero]
        _ = ((finite_sum_objective fi) xStar).toReal := by rw [hx0_eq]
        _ = fOpt := optimal_point_toReal_eq_fOpt h_problem hxStar
    have hright_zero :
        (2 * (2 + Real.log 3)) * (m : ℝ) * h_incremental.L * Real.sqrt Θ /
          Real.sqrt ((k : ℝ) + 2) = 0 := by
      simp [hTheta_zero]
    rw [hright_zero]
    dsimp [bestGap] at hbest_nonneg ⊢
    linarith
  · have hTheta_pos : 0 < Θ := by
      exact lt_of_le_of_ne hΘ_nonneg (by simpa [eq_comm] using hTheta_zero)
    have hm_real_pos : 0 < (m : ℝ) := by
      exact_mod_cast hm
    have hLm_pos : 0 < h_incremental.L * (m : ℝ) := by
      exact mul_pos h_incremental.L_pos hm_real_pos
    have hsqrtTheta_pos : 0 < Real.sqrt Θ := by
      exact Real.sqrt_pos.2 hTheta_pos
    have h_stepsize_pos : ∀ n, 0 < t n := by
      intro n
      rw [h_stepsize]
      exact div_pos hsqrtTheta_pos (mul_pos hLm_pos (Real.sqrt_pos.2 (by positivity)))
    have htail_pos :
        0 < Finset.sum tail (fun n ↦ t n) := by
      -- The explicit stepsize is positive on every tail index.
      simpa [tail, Nat.add_sub_of_le (Nat.div_le_self k 2)] using
        interval_sum_pos
          (t := t) h_stepsize_pos (k / 2) (k - k / 2)
    have hinv_pos : 0 < ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k := by
      have hden :=
        ReasLib.Analysis.SpecialFunctions.HarmonicTail.sqrt_div_four_le_inverseSqrtHalfTailSum k
      exact lt_of_lt_of_le (by positivity : 0 < Real.sqrt ((k : ℝ) + 2) / 4) hden
    have hratio :
        bestGap ≤
          (((1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 (k / 2)) - xStar‖ ^ (2 : ℕ)) /
              Finset.sum tail (fun n ↦ t n)) +
            ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) *
              (Finset.sum tail (fun n ↦ (t n) ^ (2 : ℕ)) /
                Finset.sum tail (fun n ↦ t n))) := by
      -- Specialize the interval ratio bound to the half-tail `⌊k/2⌋, …, k`.
      simpa [bestGap, tail, Nat.add_sub_of_le (Nat.div_le_self k 2)] using
        best_gap_le_interval_ratio
          (h_problem := h_problem) (h_incremental := h_incremental)
          (g := g) (t := t) (x0 := x0)
          h_subgrad h_stepsize_pos hxStar (k / 2) (k - k / 2)
    have hstart_le :
        (1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 (k / 2)) - xStar‖ ^ (2 : ℕ) ≤ Θ := by
      -- The half-squared-diameter bound controls the tail starting point.
      exact hΘ.bound ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 (k / 2))).property hxStarC
    have htail_eq :
        Finset.sum tail (fun n ↦ t n) =
          (Real.sqrt Θ / (h_incremental.L * (m : ℝ))) * ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k := by
      -- Rewrite the explicit half-tail stepsize sum into the named inverse-sqrt tail sum.
      calc
        Finset.sum tail (fun n ↦ t n) =
            Finset.sum tail
              (fun n ↦ (Real.sqrt Θ / (h_incremental.L * (m : ℝ))) *
                (1 / Real.sqrt ((n : ℝ) + 1))) := by
              refine Finset.sum_congr rfl ?_
              intro n hn
              rw [h_stepsize]
              field_simp [hLm_pos.ne', show Real.sqrt ((n : ℝ) + 1) ≠ 0 by positivity]
        _ = (Real.sqrt Θ / (h_incremental.L * (m : ℝ))) *
              Finset.sum tail (fun n ↦ 1 / Real.sqrt ((n : ℝ) + 1)) := by
              rw [Finset.mul_sum]
        _ = (Real.sqrt Θ / (h_incremental.L * (m : ℝ))) * ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k := by
              rw [ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum]
    have hsqtail_eq :
        Finset.sum tail (fun n ↦ (t n) ^ (2 : ℕ)) =
          (Θ / (h_incremental.L * (m : ℝ)) ^ (2 : ℕ)) * ReasLib.Analysis.SpecialFunctions.HarmonicTail.harmonicHalfTailSum k := by
      -- Rewrite the squared explicit stepsizes into the named harmonic half-tail sum.
      calc
        Finset.sum tail (fun n ↦ (t n) ^ (2 : ℕ)) =
            Finset.sum tail
              (fun n ↦ (Θ / (h_incremental.L * (m : ℝ)) ^ (2 : ℕ)) *
                (1 / ((n : ℝ) + 1))) := by
              refine Finset.sum_congr rfl ?_
              intro n hn
              rw [h_stepsize]
              field_simp [pow_two, hLm_pos.ne', show ((n : ℝ) + 1) ≠ 0 by positivity,
                show Real.sqrt ((n : ℝ) + 1) ≠ 0 by positivity, Real.sq_sqrt hΘ_nonneg]
              rw [Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)]
              rw [Real.sq_sqrt hΘ_nonneg]
              ring
        _ = (Θ / (h_incremental.L * (m : ℝ)) ^ (2 : ℕ)) *
              Finset.sum tail (fun n ↦ 1 / ((n : ℝ) + 1)) := by
              rw [Finset.mul_sum]
        _ = (Θ / (h_incremental.L * (m : ℝ)) ^ (2 : ℕ)) * ReasLib.Analysis.SpecialFunctions.HarmonicTail.harmonicHalfTailSum k := by
              rw [ReasLib.Analysis.SpecialFunctions.HarmonicTail.harmonicHalfTailSum]
    have hfirst_le :
        (((1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 (k / 2)) - xStar‖ ^ (2 : ℕ)) /
            Finset.sum tail (fun n ↦ t n)) ≤
          (h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2) *
            (2 / ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k) := by
      have hbound :
          (((1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 (k / 2)) - xStar‖ ^ (2 : ℕ)) /
              Finset.sum tail (fun n ↦ t n)) ≤
            Θ / Finset.sum tail (fun n ↦ t n) := by
        exact div_le_div_of_nonneg_right hstart_le htail_pos.le
      refine hbound.trans ?_
      rw [htail_eq]
      field_simp [hLm_pos.ne', hsqrtTheta_pos.ne', hinv_pos.ne']
      rw [Real.sq_sqrt hΘ_nonneg]
    have hsecond_eq :
        ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) *
            (Finset.sum tail (fun n ↦ (t n) ^ (2 : ℕ)) /
              Finset.sum tail (fun n ↦ t n))) =
          (h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2) *
            (ReasLib.Analysis.SpecialFunctions.HarmonicTail.harmonicHalfTailSum k / ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k) := by
      -- The quadratic ratio simplifies to the harmonic half-tail ratio after substituting the
      -- explicit stepsize formula.
      rw [hsqtail_eq, htail_eq]
      field_simp [pow_two, hLm_pos.ne', hsqrtTheta_pos.ne', hinv_pos.ne']
      rw [Real.sq_sqrt hΘ_nonneg]
      ring
    have hmain_ratio :
        bestGap ≤
          (h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2) *
            ((2 + ReasLib.Analysis.SpecialFunctions.HarmonicTail.harmonicHalfTailSum k) / ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k) := by
      have hfactor_nonneg :
          0 ≤ h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2 := by
        positivity
      calc
        bestGap ≤
            (((1 / 2 : ℝ) * ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 (k / 2)) - xStar‖ ^ (2 : ℕ)) /
                Finset.sum tail (fun n ↦ t n)) +
              ((((m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) / 2) *
                (Finset.sum tail (fun n ↦ (t n) ^ (2 : ℕ)) /
                  Finset.sum tail (fun n ↦ t n))) := hratio
        _ ≤
            (h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2) *
                (2 / ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k) +
              (h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2) *
                (ReasLib.Analysis.SpecialFunctions.HarmonicTail.harmonicHalfTailSum k / ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k) := by
              rw [hsecond_eq]
              exact add_le_add hfirst_le le_rfl
        _ =
            (h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2) *
              ((2 + ReasLib.Analysis.SpecialFunctions.HarmonicTail.harmonicHalfTailSum k) / ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k) := by
              field_simp [hinv_pos.ne']
    have htail_ratio :=
      ReasLib.Analysis.SpecialFunctions.HarmonicTail.harmonic_half_tail_ratio_le_log_three_bound 2 (by positivity : 0 ≤ (2 : ℝ)) k
    have hfactor_nonneg :
        0 ≤ h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2 := by
      positivity
    have hfinal :
        (h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2) *
            ((2 + ReasLib.Analysis.SpecialFunctions.HarmonicTail.harmonicHalfTailSum k) / ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k) ≤
          (h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2) *
            ((4 * (2 + Real.log 3)) / Real.sqrt ((k : ℝ) + 2)) := by
      exact mul_le_mul_of_nonneg_left htail_ratio hfactor_nonneg
    calc
      best_achieved_function_value
          (fun y : E ↦ ((finite_sum_objective fi) y).toReal)
          (fun n ↦ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 n)) k - fOpt = bestGap := by
        rfl
      _ ≤
          (h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2) *
            ((2 + ReasLib.Analysis.SpecialFunctions.HarmonicTail.harmonicHalfTailSum k) / ReasLib.Analysis.SpecialFunctions.HarmonicTail.inverseSqrtHalfTailSum k) := hmain_ratio
      _ ≤
          (h_incremental.L * (m : ℝ) * Real.sqrt Θ / 2) *
            ((4 * (2 + Real.log 3)) / Real.sqrt ((k : ℝ) + 2)) := hfinal
      _ =
          (2 * (2 + Real.log 3)) * (m : ℝ) * h_incremental.L * Real.sqrt Θ /
            Real.sqrt ((k : ℝ) + 2) := by
          field_simp [show Real.sqrt ((k : ℝ) + 2) ≠ 0 by positivity]
          ring

end IncrementalProjectedSubgradient
