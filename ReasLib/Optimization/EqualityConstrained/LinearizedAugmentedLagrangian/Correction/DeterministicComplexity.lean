/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.DeterministicLocalization
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.DeterministicResidual
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.IterationBudget
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.Trace
public import ReasLib.Analysis.Asymptotics.NatCeil
public import ReasLib.Data.Finset.AdjacentSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic complexity of corrected LALM

Under the corrected deterministic region condition, a Lyapunov lower bound and
one-step descent control the sum of squared base steps. The corrected residual
comparison bounds the mean squared KKT residual at successor iterates 2 through
`K` by the deterministic complexity constant divided by `K - 1`.

At the prescribed budget, some successor is an approximate KKT pair for the
given positive tolerance. Iterations, first-order evaluations, primal solves,
and correction solves are all `O(ε⁻²)` as the tolerance tends to zero.
-/

public section

open Filter Topology
open scoped BigOperators InnerProductSpace LALM NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
namespace Run

/-- The concrete corrected deterministic budget is at
least two and dominates its inverse-square residual threshold. -/
private lemma deterministicIterationBudget_spec
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (ε : ℝ≥0) :
    2 ≤ deterministicIterationBudget h params run ε ∧
      deterministicComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2 ≤
        (deterministicIterationBudget h params run ε : ℝ) - 1 := by
  -- The two-unit overhead gives the lower bound, while the ceiling gives the threshold.
  constructor
  · rw [deterministicIterationBudget_def]
    omega
  · rw [deterministicIterationBudget_def]
    have hceiling := Nat.le_ceil
      (deterministicComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2)
    norm_num at hceiling ⊢
    linarith

/-- Global corrected Lyapunov descent and its lower
bound telescope to a bound on all sampled squared base steps. -/
private lemma summedBaseStepSq_le_lyapunovGap
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_descent : ∀ k, 1 ≤ k →
      run.lyapunov h params (k + 1) ≤
        run.lyapunov h params k -
          (params.beta / 4) * ‖run.baseStep k‖ ^ 2)
    (h_lower : ∀ k, 1 ≤ k →
      lyapunovLowerBound h params ≤ run.lyapunov h params k)
    (K : ℕ) (hK : 2 ≤ K) :
    (∑ k ∈ Finset.Icc 1 (K - 1), ‖run.baseStep k‖ ^ 2) ≤
      4 * (run.lyapunov h params 1 - lyapunovLowerBound h params) /
        params.beta := by
  have hinterval : Finset.Icc 1 (K - 1) = Finset.Ico 1 K := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  -- Sum the one-step rank decreases over the complete sampling interval.
  have hdescentSum :
      (∑ k ∈ Finset.Icc 1 (K - 1),
          (params.beta / 4) * ‖run.baseStep k‖ ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 (K - 1),
          (run.lyapunov h params k - run.lyapunov h params (k + 1)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkBounds := Finset.mem_Icc.mp hk
    have hstep := h_descent k hkBounds.1
    linarith
  -- Range telescoping leaves the initial-to-terminal Lyapunov gap.
  have htelescope :
      (∑ k ∈ Finset.Icc 1 (K - 1),
          (run.lyapunov h params k - run.lyapunov h params (k + 1))) =
        run.lyapunov h params 1 - run.lyapunov h params K := by
    have hendpointLeft : 1 + (K - 1) = K := by omega
    have hendpointRight : K - 1 + 1 = K := by omega
    rw [hinterval, Finset.sum_Ico_eq_sum_range]
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      hendpointLeft, hendpointRight] using
      (Finset.sum_range_sub' (fun k ↦ run.lyapunov h params (k + 1)) (K - 1))
  have hlower := h_lower K (by omega)
  have henergy :
      (params.beta / 4) *
          (∑ k ∈ Finset.Icc 1 (K - 1), ‖run.baseStep k‖ ^ 2) ≤
        run.lyapunov h params 1 - lyapunovLowerBound h params := by
    rw [← Finset.mul_sum, htelescope] at hdescentSum
    linarith
  -- Divide by the positive proximal coefficient only after telescoping.
  have hscalingNonneg : 0 ≤ 4 / (params.beta : ℝ) := by positivity
  calc
    (∑ k ∈ Finset.Icc 1 (K - 1), ‖run.baseStep k‖ ^ 2) =
        (4 / params.beta) *
          ((params.beta / 4) *
            ∑ k ∈ Finset.Icc 1 (K - 1), ‖run.baseStep k‖ ^ 2) := by
      field_simp [run.beta_pos.ne']
    _ ≤ (4 / params.beta) *
        (run.lyapunov h params 1 - lyapunovLowerBound h params) :=
      mul_le_mul_of_nonneg_left henergy hscalingNonneg
    _ = 4 * (run.lyapunov h params 1 - lyapunovLowerBound h params) /
        params.beta := by ring

/-- Global corrected admissibility and Lyapunov control
bound the sampled residual sum by the deterministic complexity constant. -/
private lemma sumResidualSq_le_deterministicComplexityConstant
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_prefix : ∀ N, run.IsAdmissiblePrefix h N)
    (h_descent : ∀ k, 1 ≤ k →
      run.lyapunov h params (k + 1) ≤
        run.lyapunov h params k -
          (params.beta / 4) * ‖run.baseStep k‖ ^ 2)
    (h_lower : ∀ k, 1 ≤ k →
      lyapunovLowerBound h params ≤ run.lyapunov h params k)
    (K : ℕ) (hK : 2 ≤ K) :
    (∑ k ∈ Finset.Icc 1 (K - 1),
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2) ≤
        deterministicComplexityConstant h params run := by
  have hmultiplierComparison :
      0 ≤ multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [multiplierPrimalConstant_def]
    positivity
  have hresidualComparison :
      0 ≤ Residual.comparisonConstant
        (primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound)
        (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound) params.rho := by
    rw [Residual.comparisonConstant_def]
    exact add_nonneg (sq_nonneg _)
      (div_nonneg hmultiplierComparison (sq_nonneg _))
  -- Sum the pointwise corrected residual comparison over the admissible prefix.
  have hpointwise :
      (∑ k ∈ Finset.Icc 1 (K - 1),
        KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 (K - 1),
        Residual.comparisonConstant
          (primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound)
          (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound) params.rho *
          (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkBounds := Finset.mem_Icc.mp hk
    have hklt : k < K := by omega
    exact residual_sq_le h params run (h_prefix K) hkBounds.1 hklt
  have hadjacent := Finset.sum_adjacent_le_first_add_two_mul (fun k ↦ ‖run.baseStep k‖ ^ 2) K hK
    (fun k ↦ sq_nonneg ‖run.baseStep k‖)
  have hsteps := summedBaseStepSq_le_lyapunovGap h params run
    h_descent h_lower K hK
  have hdeltaNonneg : 0 ≤ (params.delta : ℝ) := by positivity
  have hinitial : ‖run.baseStep 0‖ ^ 2 ≤ params.delta ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hdeltaNonneg).2
      (run.norm_baseStep_le h params (h_prefix 1) (Nat.zero_lt_succ 0))
  -- Combine adjacency and energy estimates in the complexity-constant normal form.
  calc
    (∑ k ∈ Finset.Icc 1 (K - 1),
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 (K - 1),
          Residual.comparisonConstant
            (primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound)
            (multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound) params.rho *
            (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := hpointwise
    _ = Residual.comparisonConstant
          (primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound)
          (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound) params.rho *
          ∑ k ∈ Finset.Icc 1 (K - 1),
            (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ Residual.comparisonConstant
          (primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound)
          (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound) params.rho *
          (‖run.baseStep 0‖ ^ 2 +
            2 * ∑ k ∈ Finset.Icc 1 (K - 1), ‖run.baseStep k‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hadjacent hresidualComparison
    _ ≤ Residual.comparisonConstant
          (primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound)
          (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound) params.rho *
          (params.delta ^ 2 +
            2 * (4 * (run.lyapunov h params 1 - lyapunovLowerBound h params) /
              params.beta)) := by
      gcongr
    _ = deterministicComplexityConstant h params run := by
      rw [deterministicComplexityConstant_def]
      ring

/-- The uniform sampled squared residual is bounded by
the deterministic complexity constant divided by the sample count. -/
private lemma expectResidualSq_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_prefix : ∀ N, run.IsAdmissiblePrefix h N)
    (h_descent : ∀ k, 1 ≤ k →
      run.lyapunov h params (k + 1) ≤
        run.lyapunov h params k -
          (params.beta / 4) * ‖run.baseStep k‖ ^ 2)
    (h_lower : ∀ k, 1 ≤ k →
      lyapunovLowerBound h params ≤ run.lyapunov h params k)
    (K : ℕ) (hK : 2 ≤ K) :
    (𝔼 k ∈ Finset.Icc 1 (K - 1),
        KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2) ≤
      deterministicComplexityConstant h params run / ((K : ℝ) - 1) := by
  have hsum := sumResidualSq_le_deterministicComplexityConstant h params run
    h_prefix h_descent h_lower K hK
  have hcard : (Finset.Icc 1 (K - 1)).card = K - 1 := by
    simp only [Nat.card_Icc]
    omega
  have hdenominator : 0 < (K : ℝ) - 1 := by
    have hKreal : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
    linarith
  -- Rewrite the finite expectation as a sum divided by its positive cardinality.
  rw [Finset.expect_eq_sum_div_card, hcard, Nat.cast_sub (by omega), Nat.cast_one]
  exact (div_le_div_iff_of_pos_right hdenominator).2 hsum

/-- Once the corrected deterministic analytic
interfaces and exact iteration threshold hold, a sampled iterate is an `ε`-KKT pair. -/
private lemma existsApproximatePair_of_iterationBound
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_prefix : ∀ N, run.IsAdmissiblePrefix h N)
    (h_descent : ∀ k, 1 ≤ k →
      run.lyapunov h params (k + 1) ≤
        run.lyapunov h params k -
          (params.beta / 4) * ‖run.baseStep k‖ ^ 2)
    (h_lower : ∀ k, 1 ≤ k →
      lyapunovLowerBound h params ≤ run.lyapunov h params k)
    (K : ℕ) (hK : 2 ≤ K) (ε : ℝ≥0) (ε_pos : 0 < ε)
    (h_iterations :
      deterministicComplexityConstant h params run * ε⁻¹ ^ 2 ≤ (K : ℝ) - 1) :
    ∃ k ∈ Finset.Icc 1 (K - 1),
      KKT.IsApproximatePair f c ε (run.point (k + 1)) (run.multiplier (k + 1)) := by
  have hsample : (Finset.Icc 1 (K - 1)).Nonempty :=
    Finset.nonempty_Icc.mpr (Nat.le_sub_of_add_le hK)
  obtain ⟨k, hk, hmin⟩ := (Finset.Icc 1 (K - 1)).exists_min_image
    (fun j ↦ KKT.residual f c (run.point (j + 1)) (run.multiplier (j + 1)) ^ 2)
    hsample
  refine ⟨k, hk, ?_⟩
  -- Minimality and the uniform expectation give the selected squared-residual rate.
  have hminExpectation := Finset.le_expect hsample hmin
  have hrate := expectResidualSq_le h params run h_prefix h_descent h_lower K hK
  have hsquaredRate :
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 ≤
        deterministicComplexityConstant h params run / ((K : ℝ) - 1) :=
    hminExpectation.trans hrate
  have hεreal : 0 < (ε : ℝ) := by
    exact_mod_cast ε_pos
  have hdenominator : 0 < (K : ℝ) - 1 := by
    have hKreal : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
    linarith
  -- Cancel the inverse-square threshold only after casting it to `ℝ`.
  have hiterationsReal :
      deterministicComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2 ≤
        (K : ℝ) - 1 := by
    simpa only [NNReal.coe_inv] using h_iterations
  have hscaled := mul_le_mul_of_nonneg_right hiterationsReal (sq_nonneg (ε : ℝ))
  have hinverseCancellation :
      deterministicComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2 *
          (ε : ℝ) ^ 2 = deterministicComplexityConstant h params run := by
    field_simp [hεreal.ne']
  rw [hinverseCancellation] at hscaled
  have hconstantDiv :
      deterministicComplexityConstant h params run / ((K : ℝ) - 1) ≤
        (ε : ℝ) ^ 2 := by
    apply (div_le_iff₀ hdenominator).2
    nlinarith
  have hsquared :
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 ≤
        (ε : ℝ) ^ 2 := hsquaredRate.trans hconstantDiv
  have hresidualNonneg :
      0 ≤ KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) := by
    rw [KKT.residual_def]
    positivity
  have hresidual :
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ≤
        (ε : ℝ) :=
    (sq_le_sq₀ hresidualNonneg ε.coe_nonneg).mp hsquared
  exact KKT.IsApproximatePair.of_residual_le hresidual

/-- The corrected deterministic budget attains an `ε`-KKT pair. -/
theorem existsApproximatePair
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (h_region : DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (ε : ℝ≥0) (ε_pos : 0 < ε) :
    ∃ k ∈ Finset.Icc 1 (deterministicIterationBudget h params run ε - 1),
      KKT.IsApproximatePair f c ε (run.point (k + 1)) (run.multiplier (k + 1)) := by
  -- Global localization supplies every finite prefix needed by the analytic estimates.
  have hprefix : ∀ N, run.IsAdmissiblePrefix h N :=
    fun N ↦ run.allPrefixesAdmissible h params h_region N
  have hdescent : ∀ k, 1 ≤ k →
      run.lyapunov h params (k + 1) ≤
        run.lyapunov h params k -
          (params.beta / 4) * ‖run.baseStep k‖ ^ 2 := by
    intro k hk
    exact run.lyapunov_succ_le h params (hprefix (k + 1)) hk
      (Nat.lt_succ_self k)
  have hlower : ∀ k, 1 ≤ k →
      lyapunovLowerBound h params ≤ run.lyapunov h params k := by
    intro k hk
    exact run.lyapunovLowerBound_le_lyapunov h params (hprefix k) hk (Nat.le_refl k)
  have hbudget := deterministicIterationBudget_spec h params run ε
  -- Telescope the controlled base-step energy and select a minimal residual iterate.
  apply existsApproximatePair_of_iterationBound h params run hprefix hdescent hlower
    (deterministicIterationBudget h params run ε) hbudget.1 ε ε_pos
  simpa only [NNReal.coe_inv] using hbudget.2

/-- Corrected deterministic iteration complexity is `O(ε⁻²)`. -/
theorem iterationCount_isBigO
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    (fun ε : ℝ≥0 ↦
      (run.iterationCount (deterministicIterationBudget h params run ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  simpa only [iterationCount_spec, deterministicIterationBudget_def] using
      Asymptotics.natCeil_mul_inv_sq_add_two_isBigO (deterministicComplexityConstant h params run)

/-- Corrected deterministic first-order oracle complexity is
`O(ε⁻²)`. -/
theorem firstOrderEvaluationCount_isBigO
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    (fun ε : ℝ≥0 ↦ (run.firstOrderEvaluationCount
      (deterministicIterationBudget h params run ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Normalize the opaque counter and budget through their owner-side equations.
  simpa only [firstOrderEvaluationCount_spec, deterministicIterationBudget_def] using
      Asymptotics.natCeil_mul_inv_sq_add_two_isBigO (deterministicComplexityConstant h params run)

/-- Corrected deterministic primal linear-system solve
complexity is `O(ε⁻²)`. -/
theorem primalSolveCount_isBigO
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    (fun ε : ℝ≥0 ↦
      (run.primalSolveCount (deterministicIterationBudget h params run ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Normalize the opaque counter and budget through their owner-side equations.
  simpa only [primalSolveCount_spec, deterministicIterationBudget_def] using
      Asymptotics.natCeil_mul_inv_sq_add_two_isBigO (deterministicComplexityConstant h params run)

/-- Corrected deterministic correction-solve complexity is
`O(ε⁻²)`. -/
theorem correctionSolveCount_isBigO
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    (fun ε : ℝ≥0 ↦ (run.correctionSolveCount
      (deterministicIterationBudget h params run ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Normalize the opaque counter and budget through their owner-side equations.
  simpa only [correctionSolveCount_spec, deterministicIterationBudget_def] using
      Asymptotics.natCeil_mul_inv_sq_add_two_isBigO (deterministicComplexityConstant h params run)

end Run

end LALM.Correction

end
