/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import ReasLib.Data.Nat.FeasibleSubsequence
public import ReasLib.Optimization.BestValue.ClosedBall

/-!
# Best-value bounds for cutting-plane queries

For a Lipschitz objective minimized at the center of a closed ball, a
distance bound for a feasible query yields a bound on the best objective
gap over the prefix through that query. The bound multiplies the geometric
distance estimate by the Lipschitz constant and retains its dimension-dependent
decay factor and volume ratio.

The raw-query version locates a feasible query in the feasible subsequence
by counting earlier feasible queries.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

public section

open MeasureTheory

namespace CuttingPlane

/-- If an `M`-Lipschitz objective is minimized at the center of a closed ball and the selected
sample `xSeq (i k)` lies in that ball, the geometric distance bound at that sample transfers
to the objective gap for the inclusive prefix through `i k`, with factor `M`. The bound uses
the ratio of the measures of the comparison ball and `Q` and the dimension of the space. -/
theorem bestValue_gap_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E)
    {f : E → ℝ} {xStar x0 : E} {R : ℝ} {M : NNReal} {Q : Set E}
    {xSeq : ℕ → E} {i : ℕ → ℕ}
    (k : ℕ)
    (hf_lipschitz : LipschitzOnWith M f (Metric.closedBall xStar R))
    (hxStar_opt : IsMinOn f (Metric.closedBall xStar R) xStar)
    (hselected_mem : xSeq (i k) ∈ Metric.closedBall xStar R)
    (hselected_dist :
      ‖xSeq (i k) - xStar‖ ≤
        R *
          Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
            Real.rpow
              (Measure.real μ (Metric.closedBall x0 R) / Measure.real μ Q)
              (1 / (Module.finrank ℝ E : ℝ))) :
    (⨅ j : Fin (i k + 1), f (xSeq j)) -
        sInf (f '' Metric.closedBall xStar R) ≤
      (M : ℝ) * R *
        Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
          Real.rpow
            (Measure.real μ (Metric.closedBall x0 R) / Measure.real μ Q)
            (1 / (Module.finrank ℝ E : ℝ)) := by
  rw [← best_achieved_function_value_eq_iInf f xSeq (i k)]
  rw [← dist_eq_norm] at hselected_dist
  simpa only [mul_assoc] using
    (IsMinOn.bestValue_gap_le_of_dist_le (xSeq := xSeq) (i k)
      hf_lipschitz hxStar_opt hselected_mem hselected_dist)

/-- For a feasible raw query `querySeq k` in the closed ball of an `M`-Lipschitz objective
minimized at its center, an assumed geometric distance bound transfers to the best objective
gap among the feasible queries through `k`. The inclusive prefix of the feasible subsequence
ends at the number of feasible raw indices strictly before `k`. -/
theorem bestValue_gap_le_of_feasible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E)
    {f : E → ℝ} {Q : Set E} {querySeq : ℕ → E} {xStar x0 : E} {R : ℝ} {M : NNReal}
    (k : ℕ)
    (hf_lipschitz : LipschitzOnWith M f (Metric.closedBall xStar R))
    (hxStar_opt : IsMinOn f (Metric.closedBall xStar R) xStar)
    (hk : querySeq k ∈ Q)
    (hquery_mem : querySeq k ∈ Metric.closedBall xStar R)
    (hquery_dist :
      ‖querySeq k - xStar‖ ≤
        R *
          Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
            Real.rpow
              (Measure.real μ (Metric.closedBall x0 R) / Measure.real μ Q)
              (1 / (Module.finrank ℝ E : ℝ))) :
    (⨅ j : Fin (@Nat.count (fun j ↦ querySeq j ∈ Q) (Classical.decPred _) k + 1),
      f (feasibleSubsequence Q querySeq j)) -
        sInf (f '' Metric.closedBall xStar R) ≤
      (M : ℝ) * R *
        Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
          Real.rpow
            (Measure.real μ (Metric.closedBall x0 R) / Measure.real μ Q)
            (1 / (Module.finrank ℝ E : ℝ)) := by
  let X : ℕ → E := feasibleSubsequence Q querySeq
  let i : ℕ → ℕ := @Nat.count (fun j ↦ querySeq j ∈ Q) (Classical.decPred _)
  have hselected_eq : X (i k) = querySeq k :=
    feasibleSubsequence_count_eq_self_of_feasible Q querySeq hk
  have hselected_mem : X (i k) ∈ Metric.closedBall xStar R := by
    rw [hselected_eq]
    exact hquery_mem
  rw [← hselected_eq] at hquery_dist
  simpa only [X, i] using
    (bestValue_gap_le μ (xSeq := X) (i := i) k
      hf_lipschitz hxStar_opt hselected_mem hquery_dist)

end CuttingPlane
