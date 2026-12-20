/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Subgradient.FiniteSum
public import ReasLib.Optimization.Algorithms.Subgradient.StochasticRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Real.Sqrt

/-!
# Rates for finite-sum stochastic projected subgradient

For the sampled finite-sum method with the diameter-based step-size rule, a
bound on the stochastic oracle gives an expected running-best objective gap
of at most `δ B √(2 Θ) / √(k + 2)` for `k ≥ 2`. Here `Θ` bounds half
the squared diameter of the feasible set and `B = √m · √(∑ i, (L i)²)`
combines the component bounds.

Solving this estimate for the iteration index gives a sufficient iteration
count for any positive target gap `ε`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

namespace FiniteSumStochasticSubgradient

universe u v

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

variable {E : Type u} {Ω : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [MeasurableSpace E] [BorelSpace E]
variable {f : E → ℝ} {C XStar : Set E} {fOpt δ Θ : ℝ} {m : ℕ}
variable (L : Fin m → ℝ)
variable (h_problem : IsConstrainedConvexProblem (fun x : E ↦ (f x : EReal)) C XStar fOpt)
variable (i : ℕ → Ω → Fin m) (g : ℕ → C → Fin m → E) (x0 : C)

/-- If the oracle along the sampled finite-sum iterates satisfies
`2 (1 + log 3) L_tilde_f ≤ δ B`, where `B = √m · √(∑ i, (L i)²)`, and the named finite-sum
stepsize agrees with the rule for a half-squared-diameter bound `Θ` on `C`, then the
expected running-best objective gap through `k ≥ 2` is at most `δ B √(2 Θ) / √(k + 2)`. -/
public theorem bestGap_le
    (h_oracle :
      StochasticProjectedSubgradientOracle μ f
        (fun n ω ↦ (finite_sum_stochastic_projected_subgradient_method
              C h_problem.feasible_closed h_problem.feasible_convex Θ L i g x0 n ω : E))
        (fun n ω ↦ g n (finite_sum_stochastic_projected_subgradient_method
              C h_problem.feasible_closed h_problem.feasible_convex Θ L i g x0 n ω) (i n ω)))
    (hΘ : C.HasHalfSquaredDiameterBound Θ)
    (h_stepsize :
      projectedSubgradientUsesHalfSquaredDiameterStepsize Θ h_oracle.L_tilde_f
        (finite_sum_stochastic_projected_subgradient_stepsize Θ L))
    (h_oracle_bound :
      (2 * (1 + Real.log 3)) * h_oracle.L_tilde_f ≤
        δ * finite_sum_stochastic_subgradient_bound_constant L)
    {k : ℕ} (hk : 2 ≤ k) :
    μ[fun ω ↦ best_achieved_function_value f
      (fun n ↦ (finite_sum_stochastic_projected_subgradient_method
          C h_problem.feasible_closed h_problem.feasible_convex Θ L i g x0 n ω : E)) k] - fOpt ≤
      δ * finite_sum_stochastic_subgradient_bound_constant L *
        Real.sqrt (2 * Θ) / Real.sqrt ((k : ℝ) + 2) := by
  have h_rate :
      μ[fun ω ↦ best_achieved_function_value f
        (fun n ↦ (finite_sum_stochastic_projected_subgradient_method
            C h_problem.feasible_closed h_problem.feasible_convex Θ L i g x0 n ω : E)) k] - fOpt ≤
        (2 * (1 + Real.log 3)) * h_oracle.L_tilde_f * Real.sqrt (2 * Θ) /
          Real.sqrt ((k : ℝ) + 2) :=
    StochasticProjectedSubgradient.bestGap_le_of_diameter
      h_problem (fun n x ω ↦ g n x (i n ω))
      (finite_sum_stochastic_projected_subgradient_stepsize Θ L) x0
      h_oracle hΘ
      (projectedSubgradientUsesHalfSquaredDiameterStepsize_apply h_stepsize) hk
  have h_num :
      (2 * (1 + Real.log 3)) * h_oracle.L_tilde_f * Real.sqrt (2 * Θ) ≤
        δ * finite_sum_stochastic_subgradient_bound_constant L * Real.sqrt (2 * Θ) := by
    exact mul_le_mul_of_nonneg_right h_oracle_bound (Real.sqrt_nonneg _)
  have h_const :
      (2 * (1 + Real.log 3)) * h_oracle.L_tilde_f * Real.sqrt (2 * Θ) /
          Real.sqrt ((k : ℝ) + 2) ≤
        δ * finite_sum_stochastic_subgradient_bound_constant L * Real.sqrt (2 * Θ) /
          Real.sqrt ((k : ℝ) + 2) := by
    exact div_le_div_of_nonneg_right h_num (Real.sqrt_nonneg _)
  exact h_rate.trans h_const

/-- Under the finite-sum oracle bound and half-squared-diameter stepsize rule, the expected
running-best objective gap is at most `ε > 0` once the iteration index reaches both `2` and
`δ² (2 Θ) B² / ε² - 2`, where `B` is the aggregate component bound. -/
public theorem bestGap_le_of_iteration_count
    (h_oracle :
      StochasticProjectedSubgradientOracle μ f
        (fun n ω ↦ (finite_sum_stochastic_projected_subgradient_method
              C h_problem.feasible_closed h_problem.feasible_convex Θ L i g x0 n ω : E))
        (fun n ω ↦ g n (finite_sum_stochastic_projected_subgradient_method
              C h_problem.feasible_closed h_problem.feasible_convex Θ L i g x0 n ω) (i n ω)))
    (hΘ : C.HasHalfSquaredDiameterBound Θ)
    (h_stepsize :
      projectedSubgradientUsesHalfSquaredDiameterStepsize Θ h_oracle.L_tilde_f
        (finite_sum_stochastic_projected_subgradient_stepsize Θ L))
    (h_oracle_bound :
      (2 * (1 + Real.log 3)) * h_oracle.L_tilde_f ≤
        δ * finite_sum_stochastic_subgradient_bound_constant L)
    {ε : ℝ} (hε : 0 < ε)
    (k : ℕ)
    (hk :
      max
          (δ ^ (2 : ℕ) * (2 * Θ) *
              (finite_sum_stochastic_subgradient_bound_constant L) ^ (2 : ℕ) /
              ε ^ (2 : ℕ) - 2)
          2 ≤
        (k : ℝ)) :
    μ[fun ω ↦ best_achieved_function_value f
      (fun n ↦ (finite_sum_stochastic_projected_subgradient_method
          C h_problem.feasible_closed h_problem.feasible_convex Θ L i g x0 n ω : E)) k] - fOpt ≤ ε := by
  let B : ℝ := finite_sum_stochastic_subgradient_bound_constant L
  have hB_nonneg : 0 ≤ B := by
    dsimp [B, finite_sum_stochastic_subgradient_bound_constant]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h_oracle_bound' : (2 * (1 + Real.log 3)) * h_oracle.L_tilde_f ≤ δ * B := by
    simpa [B] using h_oracle_bound
  have h_log3_pos : 0 < Real.log 3 := by
    exact Real.log_pos (by norm_num)
  have h_lhs_pos : 0 < (2 * (1 + Real.log 3)) * h_oracle.L_tilde_f := by
    nlinarith [h_log3_pos, h_oracle.L_tilde_f_pos]
  have hδ : 0 ≤ δ := by
    have h_rhs_pos : 0 < δ * B := lt_of_lt_of_le h_lhs_pos h_oracle_bound'
    by_contra hδ_neg
    have hδ_nonpos : δ ≤ 0 := le_of_lt (lt_of_not_ge hδ_neg)
    have h_rhs_nonpos : δ * B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ_nonpos hB_nonneg
    linarith
  have hk_threshold :
      δ ^ (2 : ℕ) * (2 * Θ) * B ^ (2 : ℕ) / ε ^ (2 : ℕ) - 2 ≤ (k : ℝ) := by
    simpa [B] using le_trans (le_max_left _ _) hk
  have hk_two_real : (2 : ℝ) ≤ (k : ℝ) := le_trans (le_max_right _ _) hk
  have hk_two : 2 ≤ k := by
    exact_mod_cast hk_two_real
  have hΘ_nonneg : 0 ≤ Θ := by
    simpa using hΘ.bound x0.property x0.property
  have h_twoΘ_nonneg : 0 ≤ 2 * Θ := by
    nlinarith
  let M : ℝ := δ * B * Real.sqrt (2 * Θ)
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (mul_nonneg hδ hB_nonneg) (Real.sqrt_nonneg _)
  have hM_sq : M ^ (2 : ℕ) = δ ^ (2 : ℕ) * (2 * Θ) * B ^ (2 : ℕ) := by
    dsimp [M]
    rw [pow_two]
    have hsqrt_sq : Real.sqrt (2 * Θ) * Real.sqrt (2 * Θ) = 2 * Θ := by
      nlinarith [Real.sq_sqrt h_twoΘ_nonneg]
    calc
      (δ * B * Real.sqrt (2 * Θ)) * (δ * B * Real.sqrt (2 * Θ))
          = (δ * δ) * (B * B) * (Real.sqrt (2 * Θ) * Real.sqrt (2 * Θ)) := by ring
      _ = (δ * δ) * (B * B) * (2 * Θ) := by rw [hsqrt_sq]
      _ = δ ^ (2 : ℕ) * (2 * Θ) * B ^ (2 : ℕ) := by ring
  have hk_iter : M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (((k + 1 : ℕ) : ℝ)) := by
    have :
        δ ^ (2 : ℕ) * (2 * Θ) * B ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ) + 1 := by
      nlinarith
    simpa [Nat.cast_add, hM_sq] using this
  have h_rate :
      μ[fun ω ↦ best_achieved_function_value f
        (fun n ↦ (finite_sum_stochastic_projected_subgradient_method
            C h_problem.feasible_closed h_problem.feasible_convex Θ L i g x0 n ω : E)) k] - fOpt ≤
        M / Real.sqrt ((k : ℝ) + 2) := by
    simpa [M, B] using
      bestGap_le
        L h_problem i g x0 h_oracle hΘ h_stepsize h_oracle_bound hk_two
  have h_rate_to_epsilon' : M / Real.sqrt ((k : ℝ) + (1 + 1)) ≤ ε := by
    simpa [Nat.cast_add, add_assoc, add_left_comm, add_comm] using
      rate_bound_of_iteration_count_lb M ε (k + 1) hM_nonneg hε hk_iter
  have h_rate_to_epsilon : M / Real.sqrt ((k : ℝ) + 2) ≤ ε := by
    convert h_rate_to_epsilon' using 1
    ring_nf
  exact h_rate.trans h_rate_to_epsilon

end

end FiniteSumStochasticSubgradient
