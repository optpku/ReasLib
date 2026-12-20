/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.Iteration
public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.Stepsize
public import ReasLib.Optimization.BestValue
public import ReasLib.Optimization.Problems.ConvexCompositeSmooth
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import ReasLib.Analysis.SpecificLimits.QuadraticRecurrence

/-!
# Convergence of non-Euclidean gradient descent

A norming direction and an admissible stepsize give objective decrease
proportional to the squared dual norm of the derivative. Summing the
decreases bounds the best derivative norm through iteration `k` by a
constant times `1 / √(k + 1)` when the objective has a finite infimum.
The derivative norms tend to zero when the objective values along the
trajectory are bounded below, and every cluster point is stationary.

In the convex case, a uniform bound on the distance from the initial
sublevel set to the minimizer set yields an objective gap of order
`1 / k`. The module gives the corresponding constant for exact line search.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
namespace NonEuclideanGradientMethod
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unit-ball directions attaining the norm of a continuous real functional.
Membership is the condition on the chosen directions used in the descent estimate. -/
def normingDirections (p : StrongDual ℝ E) : Set E :=
  {v | ‖v‖ ≤ 1 ∧ p v = ‖p‖}

variable {f : E → ℝ} {counterpart : ℕ → E → E} {L : NNReal} {x0 : E}

/-- A genuine norming counterpart produces sufficient decrease for the actual
non-Euclidean gradient recursion. The quadratic model comes from smoothness. -/
theorem iterate_descent (hf : is_l_smooth_on f univ L) (hL : 0 < L)
    (hadm : IsAdmissible (fun u => normingDirections (fderiv ℝ f u))
      f counterpart (fun _ => (L : ℝ)) x0) (k : ℕ) :
    f (iterate f counterpart (fun _ => (L : ℝ)) x0 (k + 1)) ≤
      f (iterate f counterpart (fun _ => (L : ℝ)) x0 k) -
        ‖fderiv ℝ f (iterate f counterpart (fun _ => (L : ℝ)) x0 k)‖ ^ 2 / (2 * (L : ℝ)) := by
  let x := iterate f counterpart (fun _ => (L : ℝ)) x0
  let v := counterpart k (x k)
  let p := fderiv ℝ f (x k)
  have hv : ‖v‖ ≤ 1 ∧ p v=‖p‖ := counterpart_mem hadm k
  have hu := hf.upper_bound convex_univ (mem_univ (x k)) (mem_univ (x (k+1)))
  have he : x (k+1)-x k = -(‖p‖/(L : ℝ)) • v := by
    dsimp only [x]
    rw [iterate_succ]
    dsimp [p, v, x]
    module
  rw [he] at hu
  simp only [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hu
  rw [hv.2] at hu
  have hv2 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v, hv.1]
  have hm := mul_le_mul_of_nonneg_left hv2
    (show 0 ≤ (L : ℝ)/2*(‖p‖/(L : ℝ))^2 by positivity)
  have heq : ‖p‖/(L : ℝ)*‖p‖-(L : ℝ)/2*(‖p‖/(L : ℝ))^2 =
      ‖p‖^2/(2*(L : ℝ)) := by field_simp; ring
  change f (x (k+1)) ≤ f (x k)-‖p‖^2/(2*(L : ℝ))
  nlinarith

/-- Bounded-below smooth non-Euclidean gradient descent has square-summable
derivative norms. No convexity or finite dimension is required. -/
theorem iterate_summable_fderiv_sq (hf : is_l_smooth_on f univ L) (hL : 0 < L)
    (hadm : IsAdmissible (fun u => normingDirections (fderiv ℝ f u))
      f counterpart (fun _ => (L : ℝ)) x0) (hlower : BddBelow (range f)) :
    Summable (fun k ↦ ‖fderiv ℝ f (iterate f counterpart (fun _ => (L : ℝ)) x0 k)‖ ^ 2) := by
  let x := iterate f counterpart (fun _ => (L : ℝ)) x0
  obtain ⟨A, hA⟩ := hlower
  apply Real.summable_of_nonneg_of_le_sub (V := fun k => 2*(L : ℝ)*f (x k))
    (L := 2*(L : ℝ)*A)
    (fun k => mul_le_mul_of_nonneg_left (hA (mem_range_self (x k))) (by positivity))
    (fun _ => sq_nonneg _)
  intro k
  have h : f (x (k + 1)) ≤ f (x k) - ‖fderiv ℝ f (x k)‖ ^ 2 / (2 * (L : ℝ)) :=
    iterate_descent hf hL hadm k
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(L : ℝ) by positivity)
  have he : 2*(L : ℝ)*(‖fderiv ℝ f (x k)‖^2/(2*(L : ℝ))) = ‖fderiv ℝ f (x k)‖^2 := by
    field_simp
  nlinarith

/-- The derivative along the fixed-curvature recursion tends to zero by smoothness and the
square-summability of the derivative norms. -/
theorem iterate_fderiv_tendsto_zero (hf : is_l_smooth_on f univ L) (hL : 0 < L)
    (hadm : IsAdmissible (fun u => normingDirections (fderiv ℝ f u))
      f counterpart (fun _ => (L : ℝ)) x0) (hlower : BddBelow (range f)) :
    Tendsto (fun k ↦ fderiv ℝ f (iterate f counterpart (fun _ => (L : ℝ)) x0 k)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using (iterate_summable_fderiv_sq hf hL hadm hlower).tendsto_atTop_zero.sqrt

/-- Every norm cluster point of the actual trajectory is stationary. -/
theorem fderiv_eq_zero_of_mapClusterPt (hf : is_l_smooth_on f univ L) (hL : 0 < L)
    (hadm : IsAdmissible (fun u => normingDirections (fderiv ℝ f u))
      f counterpart (fun _ => (L : ℝ)) x0) (hlower : BddBelow (range f))
    {p : E} (hp : MapClusterPt p atTop (iterate f counterpart (fun _ => (L : ℝ)) x0)) :
    fderiv ℝ f p = 0 := by
  obtain ⟨φ, hφ, hpφ⟩ := hp.tendsto_subseq
  have hc : Continuous (fun u => fderiv ℝ f u) := (lipschitzOnWith_univ.mp hf.2).continuous
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp hpφ)
    ((iterate_fderiv_tendsto_zero hf hL hadm hlower).comp hφ.tendsto_atTop)

end NonEuclideanGradientMethod

section GeneratedTrajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {Lf : NNReal} {counterpart : ℕ → E → E}
  {L : ℕ → PosReal} {x0 : E} {M : ℝ}

/-- For a globally smooth objective and admissible primal counterparts and stepsizes, the objective
drop of a generated step is at least M times the squared norm of the current derivative. -/
theorem non_euclidean_gradient_step_decrease_ge_dual_norm_sq
    (hf : is_l_smooth_on f Set.univ Lf)
    (hadm : NonEuclideanGradientMethod.IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (NonEuclideanGradientMethod.iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (NonEuclideanGradientMethod.counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    (k : ℕ) :
    f (NonEuclideanGradientMethod.iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k) -
      f (NonEuclideanGradientMethod.iterate f counterpart (fun n ↦ (L n : ℝ)) x0 (k + 1)) ≥
      M * ‖fderiv ℝ f
        (NonEuclideanGradientMethod.iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k)‖ ^ (2 : ℕ) := by
  exact non_euclidean_gradient_sufficient_decrease_by_stepsize_rule hf
    (NonEuclideanGradientMethod.iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
    (NonEuclideanGradientMethod.counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0)
    (fun n ↦ NonEuclideanGradientMethod.iterate_succ f counterpart (fun j ↦ (L j : ℝ)) x0 n)
    (fun n ↦ NonEuclideanGradientMethod.counterpartSequence_mem hadm n) hstepsize k

namespace NonEuclideanGradientMethod

/-- The squared minimum derivative norm through iterate k, multiplied by k + 1, is at most
the sum of the squared derivative norms over that same prefix. -/
theorem best_dual_norm_sq_mul_le_prefix_sum_sq
    (k : ℕ) :
    (k + 1 : ℝ) *
        (best_achieved_function_value (fun y : E ↦ ‖fderiv ℝ f y‖)
          (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) k) ^ (2 : ℕ) ≤
      Finset.sum (Finset.range (k + 1))
        (fun n ↦ ‖fderiv ℝ f (iterate f counterpart (fun j ↦ (L j : ℝ)) x0 n)‖ ^ (2 : ℕ)) := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  have hbest_nonneg :
      0 ≤ best_achieved_function_value (fun y : E ↦ ‖fderiv ℝ f y‖) x k := by
    -- The running minimum is itself one of the attained dual norms, hence nonnegative.
    obtain ⟨j, hj⟩ :=
      best_achieved_function_value_exists_eq (fun y : E ↦ ‖fderiv ℝ f y‖) x k
    rw [← hj]
    exact norm_nonneg _
  have hterm :
      ∀ n ∈ Finset.range (k + 1),
        (best_achieved_function_value (fun y : E ↦ ‖fderiv ℝ f y‖) x k) ^ (2 : ℕ) ≤
          ‖fderiv ℝ f (x n)‖ ^ (2 : ℕ) := by
    intro n hn
    -- Each prefix value dominates the running minimum, so the same is true after squaring.
    have hle :=
      best_achieved_function_value_le_objective_value
        (fun y : E ↦ ‖fderiv ℝ f y‖) x k n hn
    nlinarith [hbest_nonneg, norm_nonneg (fderiv ℝ f (x n)), hle]
  -- Summing the pointwise lower bound over the whole prefix gives the desired estimate.
  calc
    (k + 1 : ℝ) *
        (best_achieved_function_value (fun y : E ↦ ‖fderiv ℝ f y‖) x k) ^ (2 : ℕ) =
      Finset.sum (Finset.range (k + 1))
        (fun _ ↦ (best_achieved_function_value (fun y : E ↦ ‖fderiv ℝ f y‖) x k) ^ (2 : ℕ)) := by
      simp
    _ ≤ Finset.sum (Finset.range (k + 1)) (fun n ↦ ‖fderiv ℝ f (x n)‖ ^ (2 : ℕ)) := by
      exact Finset.sum_le_sum hterm

/-- The sum of the one-step objective drops through step k equals the objective value at the
initial point minus its value at iterate k + 1. -/
theorem objective_telescope
    (k : ℕ) :
    Finset.sum (Finset.range (k + 1))
        (fun n ↦ f (iterate f counterpart (fun j ↦ (L j : ℝ)) x0 n) -
          f (iterate f counterpart (fun j ↦ (L j : ℝ)) x0 (n + 1))) =
      f x0 - f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 (k + 1)) := by
  simpa only [iterate_zero] using
    Finset.sum_range_sub' (fun n ↦ f (iterate f counterpart (fun j ↦ (L j : ℝ)) x0 n))
      (k + 1)

/-- For a globally smooth objective and admissible primal counterparts and stepsizes, the sum of the
squared derivative norms through iterate k, scaled by M, is bounded by the initial objective
gap above the global infimum. -/
theorem prefix_sq_norm_sum_le_objective_gap
    (hf : is_l_smooth_on f Set.univ Lf)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    {fOpt : ℝ}
    (hfOpt : IsGLB (Set.range f) fOpt)
    (k : ℕ) :
    M * Finset.sum (Finset.range (k + 1))
        (fun n ↦ ‖fderiv ℝ f (iterate f counterpart (fun j ↦ (L j : ℝ)) x0 n)‖ ^ (2 : ℕ)) ≤
      f x0 - fOpt := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  change M * Finset.sum (Finset.range (k + 1)) (fun n ↦ ‖fderiv ℝ f (x n)‖ ^ (2 : ℕ)) ≤
    f x0 - fOpt
  have hsum :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ M * ‖fderiv ℝ f (x n)‖ ^ (2 : ℕ)) ≤
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ f (x n) - f (x (n + 1))) := by
    -- Summing the one-step sufficient-decrease estimate gives the prefix control.
    exact Finset.sum_le_sum fun n _ ↦
      non_euclidean_gradient_step_decrease_ge_dual_norm_sq hf hadm hstepsize n
  have hsum' :
      M * Finset.sum (Finset.range (k + 1))
          (fun n ↦ ‖fderiv ℝ f (x n)‖ ^ (2 : ℕ)) ≤
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ f (x n) - f (x (n + 1))) := by
    simpa [Finset.mul_sum] using hsum
  have htel : Finset.sum (Finset.range (k + 1)) (fun n ↦ f (x n) - f (x (n + 1))) =
      f x0 - f (x (k + 1)) :=
    objective_telescope (f := f) (counterpart := counterpart) (L := L) (x0 := x0) k
  rw [htel] at hsum'
  have hfOpt_le_terminal : fOpt ≤ f (x (k + 1)) := by
    exact hfOpt.1 ⟨x (k + 1), rfl⟩
  -- The global lower bound lets us bound the accumulated decrease by the initial gap.
  linarith

/-- For a globally smooth objective and admissible primal counterparts and stepsizes, the squared
minimum derivative norm through iterate k, scaled by the product M (k + 1), is bounded by the
initial objective gap above the global infimum. -/
theorem best_dual_norm_sq_mul_le_initial_gap
    (hf : is_l_smooth_on f Set.univ Lf)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    {fOpt : ℝ}
    (hfOpt : IsGLB (Set.range f) fOpt)
    (k : ℕ) :
    M * ((k + 1 : ℝ) *
        (best_achieved_function_value (fun y : E ↦ ‖fderiv ℝ f y‖)
          (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) k) ^ (2 : ℕ)) ≤
      f x0 - fOpt := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  have hM_nonneg : 0 ≤ M := by
    exact le_of_lt (uses_non_euclidean_gradient_stepsize_rule.parameter_pos hstepsize)
  have hbest :
      (k + 1 : ℝ) *
          (best_achieved_function_value (fun y : E ↦ ‖fderiv ℝ f y‖) x k) ^ (2 : ℕ) ≤
        Finset.sum (Finset.range (k + 1)) (fun n ↦ ‖fderiv ℝ f (x n)‖ ^ (2 : ℕ)) := by
    exact best_dual_norm_sq_mul_le_prefix_sum_sq (f := f) (counterpart := counterpart)
      (L := L) (x0 := x0) k
  have hprefix :=
    prefix_sq_norm_sum_le_objective_gap hf hadm hstepsize hfOpt k
  -- Multiplying the running-minimum comparison by the positive coefficient `M` matches the
  -- summed decrease inequality.
  exact le_trans (mul_le_mul_of_nonneg_left hbest hM_nonneg) hprefix

/-- For a globally smooth objective and admissible primal counterparts and stepsizes, the minimum
derivative norm through iterate k is bounded by the square root of the initial objective gap
above the global infimum divided by the square root of the product M (k + 1). -/
theorem best_dual_norm_up_to_le_rate
    (hf : is_l_smooth_on f Set.univ Lf)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    {fOpt : ℝ}
    (hfOpt : IsGLB (Set.range f) fOpt)
    (k : ℕ) :
    best_achieved_function_value (fun y : E ↦ ‖fderiv ℝ f y‖)
        (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) k ≤
      Real.sqrt (f x0 - fOpt) / Real.sqrt (M * (k + 1 : ℝ)) := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  change best_achieved_function_value (fun y : E ↦ ‖fderiv ℝ f y‖) x k ≤
    Real.sqrt (f x0 - fOpt) / Real.sqrt (M * (k + 1 : ℝ))
  set best : ℝ := best_achieved_function_value (fun y : E ↦ ‖fderiv ℝ f y‖) x k with hbest_def
  have hsq_gap :
      M * ((k + 1 : ℝ) * best ^ (2 : ℕ)) ≤ f x0 - fOpt := by
    simpa [hbest_def] using
      best_dual_norm_sq_mul_le_initial_gap
        hf hadm hstepsize hfOpt k
  have hbest_nonneg : 0 ≤ best := by
    rw [hbest_def]
    -- The running minimum is attained by one prefix dual norm and is therefore nonnegative.
    obtain ⟨j, hj⟩ :=
      best_achieved_function_value_exists_eq (fun y : E ↦ ‖fderiv ℝ f y‖) x k
    rw [← hj]
    exact norm_nonneg _
  have hgap_nonneg : 0 ≤ f x0 - fOpt := by
    exact sub_nonneg.mpr (hfOpt.1 ⟨x0, rfl⟩)
  have hden_pos : 0 < M * (k + 1 : ℝ) := by
    exact mul_pos
      (uses_non_euclidean_gradient_stepsize_rule.parameter_pos hstepsize)
      (by positivity)
  rw [le_div_iff₀ (Real.sqrt_pos.2 hden_pos)]
  have hsqrt_den_sq :
      Real.sqrt (M * (k + 1 : ℝ)) ^ (2 : ℕ) = M * (k + 1 : ℝ) := by
    simpa [pow_two] using Real.sq_sqrt (le_of_lt hden_pos)
  have hsqrt_gap_sq :
      Real.sqrt (f x0 - fOpt) ^ (2 : ℕ) = f x0 - fOpt := by
    simpa [pow_two] using Real.sq_sqrt hgap_nonneg
  have hsq :
      (best * Real.sqrt (M * (k + 1 : ℝ))) ^ (2 : ℕ) ≤
        Real.sqrt (f x0 - fOpt) ^ (2 : ℕ) := by
    -- Squaring both sides reduces the rate estimate to the already established squared gap bound.
    nlinarith [hsq_gap, hsqrt_den_sq, hsqrt_gap_sq]
  have hleft_nonneg : 0 ≤ best * Real.sqrt (M * (k + 1 : ℝ)) := by
    exact mul_nonneg hbest_nonneg (Real.sqrt_nonneg _)
  have hright_nonneg : 0 ≤ Real.sqrt (f x0 - fOpt) := by
    exact Real.sqrt_nonneg _
  -- Nonnegativity lets the squared comparison recover the unsquared rate inequality.
  nlinarith [hsq, hleft_nonneg, hright_nonneg]

/-- For a globally smooth objective, the objective values along the non-Euclidean gradient trajectory
are nonincreasing under admissible primal counterparts and any of the three stepsize rules. -/
theorem objective_values_antitone
    (hf : is_l_smooth_on f Set.univ Lf)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M) :
    Antitone (fun k ↦ f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k)) := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  have hMpos :
      0 < M :=
    uses_non_euclidean_gradient_stepsize_rule.parameter_pos hstepsize
  refine antitone_nat_of_succ_le ?_
  intro k
  have hdecrease :
      f (x k) - f (x (k + 1)) ≥
        M * ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ) :=
    non_euclidean_gradient_step_decrease_ge_dual_norm_sq hf hadm hstepsize k
  have hterm_nonneg :
      0 ≤ M * ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ) := by
    -- The sufficient-decrease coefficient is positive and the squared dual norm is nonnegative.
    exact mul_nonneg (le_of_lt hMpos) (sq_nonneg ‖fderiv ℝ f (x k)‖)
  -- A nonnegative one-step drop is exactly the successor monotonicity inequality.
  exact sub_nonneg.mp (le_trans hterm_nonneg hdecrease)

/-- For a globally smooth objective and admissible primal counterparts and stepsizes, successive
objective drops tend to zero if the objective values along the trajectory are bounded below. -/
theorem objective_step_tendsto_zero_of_bddBelow
    (hf : is_l_smooth_on f Set.univ Lf)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    (hbelow : BddBelow (Set.range fun k ↦ f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k))) :
    Filter.Tendsto
      (fun k ↦ f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k) -
        f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 (k + 1)))
      Filter.atTop (nhds 0) := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  have hanti := objective_values_antitone hf hadm hstepsize
  let ℓ : ℝ := ⨅ k, f (x k)
  -- The bounded antitone objective sequence converges to its infimum.
  have hobj :
      Filter.Tendsto (fun k ↦ f (x k)) Filter.atTop (nhds ℓ) :=
    tendsto_atTop_ciInf hanti hbelow
  have hobj_shift :
      Filter.Tendsto (fun k ↦ f (x (k + 1))) Filter.atTop (nhds ℓ) := by
    have hshift :
        Filter.Tendsto (fun k : ℕ ↦ k + 1) Filter.atTop Filter.atTop :=
      (show StrictMono (fun k : ℕ ↦ k + 1) from
        fun a b hab ↦ Nat.add_lt_add_right hab 1).tendsto_atTop
    simpa [ℓ] using! hobj.comp hshift
  -- Subtracting the shifted copy leaves a sequence converging to `ℓ - ℓ = 0`.
  simpa [ℓ] using hobj.sub hobj_shift

/-- For a globally smooth objective and admissible primal counterparts and stepsizes, a cluster
point of the iterates ensures that the objective values along the trajectory are bounded below. -/
theorem objective_bddBelow_of_cluster_point
    (hf : is_l_smooth_on f Set.univ Lf)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    {xBar : E}
    (hxBar : MapClusterPt xBar Filter.atTop (iterate f counterpart (fun n ↦ (L n : ℝ)) x0)) :
    BddBelow (Set.range fun k ↦ f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k)) := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  obtain ⟨ψ, hψmono, hψtendsto⟩ := MapClusterPt.tendsto_subseq hxBar
  have hanti := objective_values_antitone hf hadm hstepsize
  have hdiff :=
    (is_l_smooth_on_iff.mp hf).1 xBar (by simp)
  -- Continuity transports the subsequence convergence to the objective values.
  have hobj_tendsto :
      Filter.Tendsto (fun n ↦ f (x (ψ n))) Filter.atTop (nhds (f xBar)) :=
    let hcont : ContinuousAt f xBar := hdiff.continuousAt
    hcont.tendsto.comp hψtendsto
  rcases hobj_tendsto.bddBelow_range with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro y hy
  rcases hy with ⟨k, rfl⟩
  have hψ_ge : k ≤ ψ k := StrictMono.id_le hψmono k
  -- The antitone objective sequence dominates every term of the convergent subsequence.
  exact le_trans (hc ⟨k, rfl⟩) (hanti hψ_ge)

/-- For a globally smooth objective and admissible primal counterparts and stepsizes, a step strictly
decreases the objective exactly when the current Fréchet derivative is nonzero. -/
theorem step_strict_decrease_iff_fderiv_ne_zero
    (hf : is_l_smooth_on f Set.univ Lf)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    (k : ℕ) :
    f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 (k + 1)) <
        f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k) ↔
      fderiv ℝ f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k) ≠ 0 := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  constructor
  · intro hlt hkzero
    have hsame :=
      iterate_succ_eq_self_of_fderiv_eq_zero (L := L) k hkzero
    -- Vanishing derivative forces a fixed point, contradicting strict decrease.
    simpa [hsame] using hlt
  · intro hkzero
    have hMpos :
        0 < M :=
      uses_non_euclidean_gradient_stepsize_rule.parameter_pos hstepsize
    have hdecrease :
        f (x k) - f (x (k + 1)) ≥
          M * ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ) :=
      non_euclidean_gradient_step_decrease_ge_dual_norm_sq hf hadm hstepsize k
    have hsq_pos :
        0 < ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ) := by
      exact pow_pos (norm_pos_iff.mpr hkzero) 2
    have hdrop_pos :
        0 < f (x k) - f (x (k + 1)) := by
      -- A nonzero derivative makes the sufficient-decrease lower bound strictly positive.
      exact lt_of_lt_of_le (mul_pos hMpos hsq_pos) hdecrease
    exact sub_pos.mp hdrop_pos

/-- For a globally smooth objective and admissible primal counterparts and stepsizes, the derivative
norms along the iterates tend to zero if the objective values along the trajectory are bounded below. -/
theorem dual_norm_tendsto_zero_of_objective_bddBelow
    (hf : is_l_smooth_on f Set.univ Lf)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    (hbelow :
      BddBelow (Set.range fun k ↦ f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k))) :
    Filter.Tendsto
      (fun k ↦ ‖fderiv ℝ f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k)‖)
      Filter.atTop (nhds 0) := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  have hMpos :
      0 < M :=
    uses_non_euclidean_gradient_stepsize_rule.parameter_pos hstepsize
  have hstep_tendsto_zero :=
    objective_step_tendsto_zero_of_bddBelow hf hadm hstepsize hbelow
  have hscaled_sq_tendsto_zero :
      Filter.Tendsto
        (fun k ↦ M * ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hstep_tendsto_zero ?_ ?_
    · intro k
      exact mul_nonneg (le_of_lt hMpos) (sq_nonneg ‖fderiv ℝ f (x k)‖)
    · intro k
      exact non_euclidean_gradient_step_decrease_ge_dual_norm_sq hf hadm hstepsize k
  have hsq_eq :
      (fun k ↦ ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ)) =
        fun k ↦ (1 / M) * (M * ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ)) := by
    funext k
    field_simp [hMpos.ne']
  have hsq_tendsto_zero :
      Filter.Tendsto
        (fun k ↦ ‖fderiv ℝ f (x k)‖ ^ (2 : ℕ))
        Filter.atTop (nhds 0) := by
    rw [hsq_eq]
    simpa using hscaled_sq_tendsto_zero.const_mul (1 / M)
  have hnorm_eq_sqrt :
      ∀ k, ‖fderiv ℝ f (x k)‖ = Real.sqrt (‖fderiv ℝ f (x k)‖ ^ (2 : ℕ)) := by
    intro k
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
    exact norm_nonneg _
  have hsqrt_tendsto_zero :
      Filter.Tendsto
        (fun k ↦ Real.sqrt (‖fderiv ℝ f (x k)‖ ^ (2 : ℕ)))
        Filter.atTop (nhds 0) := by
    let hsqrt_cont : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
    simpa only [Function.comp, Real.sqrt_zero] using!
      hsqrt_cont.tendsto.comp hsq_tendsto_zero
  -- Nonnegativity lets us recover the dual norm from the square root of its square.
  have hEq :
      (fun k ↦ ‖fderiv ℝ f (x k)‖) =
        fun k ↦ Real.sqrt (‖fderiv ℝ f (x k)‖ ^ (2 : ℕ)) := by
    funext k
    exact hnorm_eq_sqrt k
  rw [hEq]
  exact hsqrt_tendsto_zero

/-- For a globally smooth objective and admissible primal counterparts and stepsizes, every sequential
cluster point of the iterates is stationary, meaning its Fréchet derivative vanishes. -/
theorem cluster_point_fderiv_eq_zero
    (hf : is_l_smooth_on f Set.univ Lf)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    {xBar : E}
    (hxBar : MapClusterPt xBar Filter.atTop (iterate f counterpart (fun n ↦ (L n : ℝ)) x0)) :
    fderiv ℝ f xBar = 0 := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  obtain ⟨ψ, hψmono, hψtendsto⟩ := MapClusterPt.tendsto_subseq hxBar
  have hbelow :=
    objective_bddBelow_of_cluster_point hf hadm hstepsize hxBar
  have hnorm_tendsto_zero :=
    dual_norm_tendsto_zero_of_objective_bddBelow hf hadm hstepsize hbelow
  have hsubseq_norm_tendsto_zero :
      Filter.Tendsto (fun n ↦ ‖fderiv ℝ f (x (ψ n))‖) Filter.atTop (nhds 0) :=
    hnorm_tendsto_zero.comp hψmono.tendsto_atTop
  have hdist_tendsto_zero :
      Filter.Tendsto (fun n ↦ ‖x (ψ n) - xBar‖) Filter.atTop (nhds 0) := by
    simpa [dist_eq_norm] using (tendsto_iff_norm_sub_tendsto_zero.mp hψtendsto)
  have hcluster_rhs_tendsto_zero :
      Filter.Tendsto
        (fun n ↦ (Lf : ℝ) * ‖x (ψ n) - xBar‖ + ‖fderiv ℝ f (x (ψ n))‖)
        Filter.atTop (nhds 0) := by
    -- Both terms in the derivative bound vanish along the extracted subsequence.
    simpa using (hdist_tendsto_zero.const_mul (Lf : ℝ)).add hsubseq_norm_tendsto_zero
  have hconst_norm_tendsto_zero :
      Filter.Tendsto (fun _ : ℕ ↦ ‖fderiv ℝ f xBar‖) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hcluster_rhs_tendsto_zero ?_ ?_
    · intro n
      exact norm_nonneg _
    · intro n
      exact is_l_smooth_on.fderiv_norm_le_add hf
  have hnorm_zero :
      ‖fderiv ℝ f xBar‖ = 0 := by
    exact tendsto_nhds_unique tendsto_const_nhds hconst_norm_tendsto_zero
  exact norm_eq_zero.mp hnorm_zero

end NonEuclideanGradientMethod

end GeneratedTrajectory

section SublevelDecrease

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {XStar : Set E} {fOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsFastProximalGradientProblem f (0 : E → EReal) XStar fOpt Lf]
variable {counterpart : ℕ → E → E} {L : ℕ → PosReal} {x0 : E} {M : ℝ} {Rα : PosReal}
variable {α : ℝ}

open NonEuclideanGradientMethod Metric

/-- If the sublevel at `α` contains the starting point and lies within distance
`Rα` of the optimal set, each admissible non-Euclidean gradient step decreases
the objective by at least `M / Rα²` times the squared current objective gap.
Here `M` is the sufficient-decrease constant of the stepsize rule. -/
theorem NonEuclideanGradientMethod.step_decrease_ge_sq_gap_of_sublevel
    (hx0 : f x0 ≤ α)
    (hRα : ∀ ⦃y : E⦄, f y ≤ α → infDist y XStar ≤ Rα)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    (k : ℕ) :
    f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k) -
      f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 (k + 1)) ≥
      (M / (Rα : ℝ) ^ 2) * (f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k) - fOpt) ^ 2 := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  let d := ‖fderiv ℝ f (x k)‖
  have hM_pos := uses_non_euclidean_gradient_stepsize_rule.parameter_pos hstepsize
  have hantitone := objective_values_antitone hproblem.f_smooth hadm hstepsize
  have hxk_le_x0 : f (x k) ≤ f x0 := by
    simpa only [iterate_zero] using hantitone (Nat.zero_le k)
  have hinfDist_le : infDist (x k) XStar ≤ Rα := hRα (hxk_le_x0.trans hx0)
  have hgap_inf : f (x k) - fOpt ≤ infDist (x k) XStar * d :=
    hproblem.f_convex.sub_le_infDist_mul_norm_fderiv (differentiableAt hadm k)
      (Set.mem_univ _) (Set.subset_univ _) hproblem.optimal_set_nonempty
      (fun _ hy ↦ IsFastProximalGradientProblem.optimal_value_eq_of_mem_optimal_set
        (Lf := Lf) hy)
  have hgap_radius : f (x k) - fOpt ≤ (Rα : ℝ) * d :=
    hgap_inf.trans (mul_le_mul_of_nonneg_right hinfDist_le (norm_nonneg _))
  have hdrop : M * d ^ 2 ≤ f (x k) - f (x (k + 1)) :=
    non_euclidean_gradient_step_decrease_ge_dual_norm_sq hproblem.f_smooth hadm hstepsize k
  have hglb := IsFastProximalGradientProblem.optimal_value_isGLB_range hproblem
  have hgap_nonneg : 0 ≤ f (x k) - fOpt := sub_nonneg.mpr (hglb.1 ⟨x k, rfl⟩)
  have hR_sq_pos : 0 < (Rα : ℝ) ^ 2 := sq_pos_of_pos (PosReal.coe_pos Rα)
  have hgap_sq : (f (x k) - fOpt) ^ 2 ≤ (Rα : ℝ) ^ 2 * d ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hgap_nonneg hgap_radius 2
  have hmul := mul_le_mul_of_nonneg_left hgap_sq hM_pos.le
  have hdiv : (M * (f (x k) - fOpt) ^ 2) / (Rα : ℝ) ^ 2 ≤ M * d ^ 2 := by
    exact (div_le_iff₀ hR_sq_pos).2 <| by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul
  calc
    f (x k) - f (x (k + 1)) ≥ M * d ^ 2 := hdrop
    _ ≥ (M * (f (x k) - fOpt) ^ 2) / (Rα : ℝ) ^ 2 := hdiv
    _ = (M / (Rα : ℝ) ^ 2) * (f (x k) - fOpt) ^ 2 := by ring

/-- If every point in the initial sublevel lies within distance `Rα` of the
optimal set, each admissible non-Euclidean gradient step decreases the objective
by at least `M / Rα²` times the squared current objective gap, where `M` is the
sufficient-decrease constant of the stepsize rule. -/
theorem non_euclidean_gradient_step_decrease_ge_sq_objective_gap
    (hRα : ∀ ⦃y : E⦄, f y ≤ f x0 → infDist y XStar ≤ Rα)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    (k : ℕ) :
    f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k) -
      f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 (k + 1)) ≥
      (M / (Rα : ℝ) ^ 2) * (f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k) - fOpt) ^ 2 :=
  step_decrease_ge_sq_gap_of_sublevel le_rfl hRα hadm hstepsize k

/-- Suppose every point in the initial sublevel of a zero-regularizer fast proximal-gradient
problem is within distance `Rα` of the optimal set. For an admissible non-Euclidean gradient
trajectory whose stepsize rule has sufficient-decrease constant `M`, the objective gap at each
positive iterate `k` is at most `(Rα² / M) / k`. -/
theorem non_euclidean_gradient_objective_gap_le_sublinear_rate
    (hRα : ∀ ⦃y : E⦄, f y ≤ f x0 → infDist y XStar ≤ Rα)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hstepsize : uses_non_euclidean_gradient_stepsize_rule f Lf
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0) M)
    (k : ℕ) (hk : 1 ≤ k) :
    f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k) - fOpt ≤
      (((Rα : ℝ) ^ (2 : ℕ)) / M) / (k : ℝ) := by
  let x := iterate f counterpart (fun n ↦ (L n : ℝ)) x0
  have hM : 0 < M :=
    hstepsize.parameter_pos
  have hRα_sq_pos : 0 < ((Rα : ℝ) ^ (2 : ℕ)) := by
    exact sq_pos_of_pos (PosReal.coe_pos Rα)
  let C : PosReal := ⟨((Rα : ℝ) ^ (2 : ℕ)) / M, div_pos hRα_sq_pos hM⟩
  have hC_inv : 1 / (C : ℝ) = M / ((Rα : ℝ) ^ (2 : ℕ)) := by
    dsimp [C]
    field_simp [hM.ne', hRα_sq_pos.ne']
  have hstep :
      ∀ n : ℕ,
        (f (x n) - fOpt) - (f (x (n + 1)) - fOpt) ≥
          (1 / (C : ℝ)) * (f (x n) - fOpt) ^ (2 : ℕ) := fun n ↦ by
    have hdecrease :=
      non_euclidean_gradient_step_decrease_ge_sq_objective_gap hRα hadm hstepsize n
    calc
      (f (x n) - fOpt) - (f (x (n + 1)) - fOpt) = f (x n) - f (x (n + 1)) := by
        ring
      _ ≥ (M / ((Rα : ℝ) ^ (2 : ℕ))) * (f (x n) - fOpt) ^ (2 : ℕ) := hdecrease
      _ = (1 / C) * (f (x n) - fOpt) ^ (2 : ℕ) := by
        rw [hC_inv]
  simpa [C] using
    sequence_le_gamma_div_of_step_difference_ge_inv_mul_sq hstep hk

/-- Suppose every point in the initial sublevel of a zero-regularizer fast proximal-gradient
problem is within distance `Rα` of the optimal set. For an admissible non-Euclidean gradient
trajectory with exact line search and a positive smoothness bound `Lf`, the objective gap at
each positive iterate `k` is at most `2 * Lf * Rα² / k`. -/
theorem NonEuclideanGradientMethod.objective_gap_le_rate_of_exact_line_search
    (hRα : ∀ ⦃y : E⦄, f y ≤ f x0 → infDist y XStar ≤ Rα)
    (hadm : IsAdmissible (fun y ↦ primalCounterparts (fderiv ℝ f y))
      f counterpart (fun n ↦ (L n : ℝ)) x0)
    (hLf : 0 < (Lf : ℝ))
    (hsearch : uses_non_euclidean_exact_line_search_stepsize_rule f
      (iterate f counterpart (fun n ↦ (L n : ℝ)) x0) L
      (counterpartSequence f counterpart (fun n ↦ (L n : ℝ)) x0))
    (k : ℕ) (hk : 1 ≤ k) :
    f (iterate f counterpart (fun n ↦ (L n : ℝ)) x0 k) - fOpt ≤
      2 * (Lf : ℝ) * (Rα : ℝ) ^ 2 / (k : ℝ) := by
  have hstepsize := hsearch.to_gradient_stepsize_rule hLf
  simpa [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    non_euclidean_gradient_objective_gap_le_sublinear_rate hRα hadm hstepsize k hk

end SublevelDecrease
