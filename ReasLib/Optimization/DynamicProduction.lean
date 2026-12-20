/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import ReasLib.Analysis.Convex.GeometricMean
public import ReasLib.Optimization.Algorithms.Subgradient.BarrierRate
public import ReasLib.Optimization.StaticProduction
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Growth rates of dynamic production strategies

The average growth rate of a realized strategy is the geometric mean of
its positive stage outputs. A bound on the shortfall in average log output
against a static strategy gives a multiplicative lower bound on the dynamic
growth rate after exponentiation. With an optimal static strategy, the
bound compares the dynamic rate with the best static efficiency, discounted
by the exponential of the negative barrier subgradient error bound.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 7.
-/

open scoped BigOperators

namespace DynamicProduction

universe u

variable {X : Type u}

/-- The average growth rate of a dynamic strategy over periods `0, ..., N` is the
geometric mean of the positive stage outputs `ψ k (x k)` along its realized feasible trace `x`.
The output sequence is extended by `1` beyond the horizon. -/
@[expose] public noncomputable def averageGrowthRate
    {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
    (x : Fin (N + 1) → P) : ℝ :=
  positiveIterateGeometricMean
    (fun i : ℕ ↦ if h : i < N + 1 then ψ ⟨i, h⟩ (x ⟨i, h⟩) else ⟨1, by positivity⟩)
    id
    N

/-- The average growth rate is the product of the `N + 1` realized stage outputs
raised to the real power `1 / (N + 1)`. -/
public theorem averageGrowthRate_eq_prod_rpow
    {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
    (x : Fin (N + 1) → P) :
    averageGrowthRate ψ x =
      Real.rpow
        (∏ k : Fin (N + 1), (ψ k (x k) : ℝ))
        ((1 : ℝ) / (N + 1 : ℝ)) := by
  rw [averageGrowthRate, positiveIterateGeometricMean_def]
  congr 1
  trans ∏ i ∈ Finset.range (N + 1),
      if h : i < N + 1 then (ψ ⟨i, h⟩ (x ⟨i, h⟩) : ℝ) else 1
  · refine Finset.prod_congr rfl ?_
    intro i hi
    by_cases h : i < N + 1
    · simp [h]
    · simp [h]
  · rw [← Fin.prod_univ_eq_prod_range
      (fun i : ℕ ↦ if h : i < N + 1 then (ψ ⟨i, h⟩ (x ⟨i, h⟩) : ℝ) else 1)
      (N + 1)]
    refine Finset.prod_congr rfl ?_
    intro i hi
    simp [i.is_lt]

/-- Exponentiating a logarithmic comparison at a fixed static strategy `xStatic` bounds
the dynamic geometric-mean growth rate below by the static geometric-mean efficiency
times `exp (-δ_N)`, where `δ_N` bounds the gap to the average realized log output. -/
public theorem averageGrowthRate_ge_static_of_log_gap
    {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
    (x : Fin (N + 1) → P)
    (xStatic : P)
    {ν : ℝ}
    (hlog_rate :
      Real.log (staticProductionAverageEfficiency ψ xStatic) -
          (∑ k : Fin (N + 1), Real.log (ψ k (x k) : ℝ)) / ((N : ℝ) + 1) ≤
        barrierSubgradientRelativeAccuracyDelta ν N) :
    averageGrowthRate ψ x ≥
      staticProductionAverageEfficiency ψ xStatic *
        Real.exp (-barrierSubgradientRelativeAccuracyDelta ν N) := by
  let outputs : Fin (N + 1) → {r : ℝ // 0 < r} := fun k ↦ ψ k (x k)
  let indices : ℕ → Fin (N + 1) := fun i ↦ ⟨i % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hStaticPos : 0 < staticProductionAverageEfficiency ψ xStatic := by
    rw [staticProductionAverageEfficiency_def, staticProductionTotalOutput_def]
    exact Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ (ψ k xStatic).property) _
  have hsum :
      Finset.sum (Finset.range (N + 1)) (fun i ↦ Real.log (outputs (indices i) : ℝ)) =
        ∑ k : Fin (N + 1), Real.log (ψ k (x k) : ℝ) := by
    calc
      Finset.sum (Finset.range (N + 1)) (fun i ↦ Real.log (outputs (indices i) : ℝ))
          = ∑ k : Fin (N + 1), Real.log (outputs (indices k) : ℝ) := by
              simpa using
                (Fin.sum_univ_eq_sum_range (fun i ↦ Real.log (outputs (indices i) : ℝ))
                  (N + 1)).symm
      _ = ∑ k : Fin (N + 1), Real.log (ψ k (x k) : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [outputs, indices, Nat.mod_eq_of_lt k.2]
  have hprod :
      (∏ k : Fin (N + 1), (ψ k (x k) : ℝ)) =
        Finset.prod (Finset.range (N + 1)) (fun i ↦ (outputs (indices i) : ℝ)) := by
    calc
      (∏ k : Fin (N + 1), (ψ k (x k) : ℝ))
          = ∏ k : Fin (N + 1), (outputs (indices k) : ℝ) := by
              refine Finset.prod_congr rfl fun k _ ↦ ?_
              simp [outputs, indices, Nat.mod_eq_of_lt k.2]
      _ = Finset.prod (Finset.range (N + 1)) (fun i ↦ (outputs (indices i) : ℝ)) := by
        simpa using
          (Fin.prod_univ_eq_prod_range (fun i ↦ (outputs (indices i) : ℝ)) (N + 1))
  have hlog_rate' :
      Real.log (staticProductionAverageEfficiency ψ xStatic) -
          (Finset.sum (Finset.range (N + 1)) fun i ↦ Real.log (outputs (indices i) : ℝ)) /
            ((N : ℝ) + 1) ≤
        barrierSubgradientRelativeAccuracyDelta ν N := by
    simpa [hsum] using hlog_rate
  have hbridge :=
    positiveIterateGeometricMean_ge_optimal_mul_exp_neg_rate_of_log_rate
      outputs
      indices
      ⟨staticProductionAverageEfficiency ψ xStatic, hStaticPos⟩
      N
      hlog_rate'
  have hdynamic :
      averageGrowthRate ψ x =
        Real.rpow
          (Finset.prod (Finset.range (N + 1)) fun i ↦ (outputs (indices i) : ℝ))
          ((1 : ℝ) / (N + 1 : ℝ)) := by
    rw [averageGrowthRate_eq_prod_rpow, ← hprod]
  rw [positiveIterateGeometricMean_def] at hbridge
  simpa [hdynamic] using hbridge

/-- If `xStatic` maximizes static total output and its log efficiency exceeds the average
realized log output by at most the barrier subgradient rate `δ_N`, then the dynamic
geometric-mean growth rate is at least the supremum of all static geometric-mean
efficiencies times `exp (-δ_N)`. -/
public theorem averageGrowthRate_ge_optimalStatic
    {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
    (x : Fin (N + 1) → P)
    (xStatic : P)
    (hoptimal : IsMaxOn (staticProductionTotalOutput ψ) Set.univ xStatic)
    {ν : ℝ}
    (hlog_rate :
      Real.log (staticProductionAverageEfficiency ψ xStatic) -
          (∑ k : Fin (N + 1), Real.log (ψ k (x k) : ℝ)) / ((N : ℝ) + 1) ≤
        barrierSubgradientRelativeAccuracyDelta ν N) :
    averageGrowthRate ψ x ≥
      sSup (Set.range (staticProductionAverageEfficiency ψ)) *
        Real.exp (-barrierSubgradientRelativeAccuracyDelta ν N) := by
  rw [staticProductionAverageEfficiency_eq_sSup_of_optimalStaticStrategy ψ xStatic hoptimal]
  exact
    averageGrowthRate_ge_static_of_log_gap
      ψ x xStatic hlog_rate

end DynamicProduction
