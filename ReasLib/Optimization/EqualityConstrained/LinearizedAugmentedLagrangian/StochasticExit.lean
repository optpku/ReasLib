/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticLocalization
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticSchedule
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RunConstruction
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedTransition
import ReasLib.Optimization.Algorithms.SPIDER.BatchMoments
import ReasLib.Probability.Independence.IntegralBound
public import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exit probability for scheduled corrected LALM attempts

The corrected SPIDER schedule bounds the expected sums of squared estimation
errors and squared base steps over the active prefix. At the first localization
exit, Lyapunov control and sublevel containment force the accumulated squared
estimation error above the error allowance divided by confidence.

Markov's inequality bounds the probability of exit by the horizon by
`confidence`. The complementary survival probability is at least
`1 - confidence`.
-/

/-!
# Exit probabilities for stochastic linearized augmented Lagrangian runs

A measurable recursion expresses the state before each batch in terms of past samples,
so the state and its survival indicator are independent of the fresh SPIDER batch.
The resulting estimator moment bounds couple with the Lyapunov estimate to bound
the expected sums of squared gradient errors and primal steps before exit.

Under the buffered localization condition, a first exit by the horizon forces
the accumulated error energy above a positive threshold. Markov's inequality bounds
the exit probability by the prescribed confidence parameter. On survival, every
segment in the prefix stays in the regularity region.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

namespace LALM.StochasticRun.Localization

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : LALM.Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+}
variable {confidence : ℝ}

/-- The active projected-gradient-error energy accumulated
through a finite horizon, with each term killed after localization exit. -/
private noncomputable def activeErrorEnergy
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range K,
    (survivalEvent run X k).indicator
      (fun ω' ↦ ENNReal.ofReal (‖run.gradientError k ω'‖ ^ 2)) ω

/-- The real-valued active projected-gradient-error
energy accumulated through a finite localization horizon. -/
private noncomputable def activeErrorEnergyReal
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K,
    (survivalEvent run X k).indicator
      (fun ω' ↦ ‖run.gradientError k ω'‖ ^ 2) ω

/-- The active `ℝ≥0∞` energy is the nonnegative
embedding of its real-valued counterpart. -/
private lemma activeErrorEnergy_eq_ofReal
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (ω : Ω) :
    activeErrorEnergy run X K ω =
      ENNReal.ofReal (activeErrorEnergyReal run X K ω) := by
  -- Commute `ofReal` through the finite nonnegative indicator sum termwise.
  unfold activeErrorEnergy activeErrorEnergyReal
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro k hk
    by_cases hactive : ω ∈ survivalEvent run X k
    · simp only [Set.indicator_of_mem hactive]
    · simp [hactive]
  · intro k hk
    by_cases hactive : ω ∈ survivalEvent run X k
    · simp only [Set.indicator_of_mem hactive]
      exact sq_nonneg _
    · simp [hactive]

/-- Active projected-gradient-error energy is almost
everywhere measurable for a measurable localization set. -/
private lemma aemeasurable_activeErrorEnergy
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    AEMeasurable (activeErrorEnergy run X K) ℙ := by
  -- Each active term inherits measurability from its restricted integrability.
  unfold activeErrorEnergy
  have hsum : AEMeasurable
      (∑ k ∈ Finset.range K, fun ω ↦
        (survivalEvent run X k).indicator
          (fun ω' ↦ ENNReal.ofReal (‖run.gradientError k ω'‖ ^ 2)) ω) ℙ := by
    apply Finset.aemeasurable_sum
    intro k hk
    have hactive := nullMeasurableSet_survivalEvent run X hX k
    have hintegrable :=
      integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k
    exact (aemeasurable_indicator_iff₀ hactive).mpr
      hintegrable.aemeasurable.ennreal_ofReal
  have hfun :
      (fun ω ↦
        ∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator
            (fun ω' ↦ ENNReal.ofReal (‖run.gradientError k ω'‖ ^ 2)) ω) =
        ∑ k ∈ Finset.range K, fun ω ↦
          (survivalEvent run X k).indicator
            (fun ω' ↦ ENNReal.ofReal (‖run.gradientError k ω'‖ ^ 2)) ω := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hfun]
  exact hsum

/-- Integrating the active error-energy random variable
recovers exactly `stoppedErrorEnergy` after passage from `ℝ` to `ℝ≥0∞`. -/
private lemma lintegral_activeErrorEnergy
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    ∫⁻ ω, activeErrorEnergy run X K ω ∂ℙ =
      ENNReal.ofReal (stoppedErrorEnergy run X K) := by
  -- Expand the finite sum and convert every active set integral separately.
  unfold activeErrorEnergy
  rw [lintegral_finsetSum']
  · rw [stoppedErrorEnergy, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro k hk
      have hactive := nullMeasurableSet_survivalEvent run X hX k
      have hintegrable :=
        integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k
      rw [lintegral_indicator₀ hactive]
      exact (ofReal_integral_eq_lintegral_ofReal hintegrable
        (ae_of_all _ fun ω ↦ sq_nonneg ‖run.gradientError k ω‖)).symm
    · intro k hk
      exact integral_nonneg fun ω ↦ sq_nonneg ‖run.gradientError k ω‖
  · intro k hk
    have hactive := nullMeasurableSet_survivalEvent run X hX k
    have hintegrable :=
      integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k
    exact (aemeasurable_indicator_iff₀ hactive).mpr
      hintegrable.aemeasurable.ennreal_ofReal

/-- Markov's inequality bounds a positive threshold
crossing of active error energy by its stopped expectation. -/
private lemma measure_activeErrorEnergy_ge_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (K : ℕ) (threshold : ℝ) (threshold_pos : 0 < threshold) :
    ℙ {ω | ENNReal.ofReal threshold ≤ activeErrorEnergy run X K ω} ≤
      ENNReal.ofReal (stoppedErrorEnergy run X K / threshold) := by
  -- Apply ENNReal-valued Markov, then identify both the integral and denominator.
  have hmarkov := meas_ge_le_lintegral_div
    (aemeasurable_activeErrorEnergy run X hX initial_mem h_region K)
    ((ENNReal.ofReal_ne_zero_iff).mpr threshold_pos) ENNReal.ofReal_ne_top
  rw [lintegral_activeErrorEnergy run X hX initial_mem h_region K] at hmarkov
  rw [ENNReal.ofReal_div_of_pos threshold_pos]
  exact hmarkov

/-- Localization of the initial point makes the gap
between the deterministic initial potential and Lyapunov lower bound nonnegative. -/
private lemma initialPotentialGap_nonneg
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) :
    0 ≤ Base.initialPotentialBound h params - (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) := by
  exact Base.initialPotentialGap_nonneg_of_mem_region h params
    (h_region.thickening_subset (Metric.self_subset_cthickening X initial_mem))

/-- The initial stochastic step allowance is strictly
positive under the localization hypotheses. -/
private lemma initialStepBound_pos
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) :
    0 < Base.initialStepBound h params := by
  exact Base.initialStepBound_pos_of_mem_region h params
    (h_region.thickening_subset (Metric.self_subset_cthickening X initial_mem))

/-- The coefficient transferring estimator error to
step energy is strictly positive. -/
private lemma errorStepConstant_pos : 0 < Base.errorStepConstant h params := by
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hlyapunovError := Base.lyapunovErrorConstant_pos h params
  rw [Base.errorStepConstant_def]
  positivity

/-- The scheduled total estimator-error allowance is
strictly positive under the localization hypotheses. -/
private lemma errorAverageConstant_pos
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) :
    0 < StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) := by
  -- Its initial-energy quotient is positive, independently of the oracle noise.
  have hinitial := initialStepBound_pos X initial_mem h_region
  have hcoefficient : 0 < Base.errorStepConstant h params := errorStepConstant_pos
  rw [StochasticComplexity.errorAverageConstant_def]
  positivity

/-- The number of active iterations before the first
exit, truncated at the prescribed finite horizon. -/
private noncomputable def activePrefixLength
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (ω : Ω) : ℕ :=
  min K ((exitTime run X ω).untopD K)

/-- The truncated active-prefix length is positive,
bounded by the horizon, and characterizes every active index below it. -/
private lemma activePrefixLength_spec
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (hK : 1 ≤ K) (ω : Ω) :
    1 ≤ activePrefixLength run X K ω ∧
      activePrefixLength run X K ω ≤ K ∧
      ∀ k < K,
        (k < activePrefixLength run X K ω ↔
          ω ∈ survivalEvent run X k) := by
  -- The canonical hitting time starts at one; truncation preserves that lower
  -- bound and makes the upper bound immediate.
  have hexitLower : (1 : WithTop ℕ) ≤ exitTime run X ω := by
    exact MeasureTheory.le_hittingAfter (u := run.point) (s := Xᶜ) (n := 1) ω
  have hdefaultLower : 1 ≤ (exitTime run X ω).untopD K := by
    rw [WithTop.le_untopD_iff (fun _ ↦ hK)]
    exact hexitLower
  refine ⟨(Nat.le_min).2 ⟨hK, hdefaultLower⟩, min_le_left _ _, ?_⟩
  intro k hk
  -- Below `K`, comparison with the truncated natural length is exactly
  -- comparison with the `WithTop`-valued hitting time.
  have hdefault :
      k < (exitTime run X ω).untopD K ↔
        (k : WithTop ℕ) < exitTime run X ω := by
    apply WithTop.lt_untopD_iff
    intro hexitTop
    simpa only [hexitTop, WithTop.untopD_top] using hk
  have hsurvival :
      ω ∈ survivalEvent run X k ↔
        (k : WithTop ℕ) < exitTime run X ω := by
    rw [mem_survivalEvent, ← not_le, exitTime_le_iff]
    simp
  rw [activePrefixLength, lt_min_iff, hdefault, hsurvival]
  simp only [hk, true_and]

/-- A survival-indicator sum is the ordinary sum over
the truncated active prefix. -/
private lemma activePrefixSum_eq
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (hK : 1 ≤ K)
    (ω : Ω) (g : ℕ → Ω → ℝ) :
    (∑ k ∈ Finset.range K,
        (survivalEvent run X k).indicator (g k) ω) =
      ∑ k ∈ Finset.range (activePrefixLength run X K ω), g k ω := by
  -- First replace each indicator by the corresponding prefix-membership test.
  have hindicator :
      (∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator (g k) ω) =
        ∑ k ∈ Finset.range K,
          if k < activePrefixLength run X K ω then g k ω else 0 := by
    apply Finset.sum_congr rfl
    intro k hkRange
    have hk : k < K := Finset.mem_range.mp hkRange
    have hactive := (activePrefixLength_spec run X K hK ω).2.2 k hk
    by_cases hkPrefix : k < activePrefixLength run X K ω
    · rw [Set.indicator_of_mem (hactive.mp hkPrefix), ite_eq_left hkPrefix]
    · rw [Set.indicator_of_notMem (fun hmem ↦ hkPrefix (hactive.mpr hmem)),
        ite_eq_right hkPrefix]
  rw [hindicator]
  -- Terms outside the shorter range vanish, so `Finset.sum_subset` removes them.
  have hsubset :
      Finset.range (activePrefixLength run X K ω) ⊆ Finset.range K :=
    Finset.range_mono (activePrefixLength_spec run X K hK ω).2.1
  have htrimmed :
      (∑ k ∈ Finset.range (activePrefixLength run X K ω),
          if k < activePrefixLength run X K ω then g k ω else 0) =
        ∑ k ∈ Finset.range K,
          if k < activePrefixLength run X K ω then g k ω else 0 :=
    Finset.sum_subset hsubset
      (fun k _hkRange hkPrefix ↦ by
        have hkNotLt : ¬k < activePrefixLength run X K ω := by
          simpa only [Finset.mem_range] using hkPrefix
        simp only [ite_eq_right hkNotLt])
  calc
    (∑ k ∈ Finset.range K,
        if k < activePrefixLength run X K ω then g k ω else 0) =
        ∑ k ∈ Finset.range (activePrefixLength run X K ω),
          if k < activePrefixLength run X K ω then g k ω else 0 := htrimmed.symm
    _ = ∑ k ∈ Finset.range (activePrefixLength run X K ω), g k ω := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [ite_eq_left (Finset.mem_range.mp hk)]

/-- Survival through a positive prefix controls its
terminal objective by the deterministic potential and the prefix error energy. -/
private lemma objectiveAtPrefixEnd_le_of_survival
    (N : ℕ) (hN : 1 ≤ N)
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (hω : ω ∈ survivalEvent run X (N - 1)) :
    f (run.point N ω) ≤ Base.deterministicObjectiveBound h params +
      2 * Base.lyapunovErrorConstant h params *
        ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 := by
  -- Expose the localized path bounds once and keep the telescope independent
  -- of the hitting-time representation.
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hbounds := preExitPrefixBounds run X initial_mem h_region ω (N - 1) hω
  have hsegments : ∀ j < N,
      segment ℝ (run.point j ω) (run.point (j + 1) ω) ⊆ h.region := by
    intro j hj
    exact hbounds.1 j (by simpa only [hpred] using hj)
  have hsteps : ∀ j < N, ‖run.step j ω‖ ≤ params.delta := by
    intro j hj
    exact hbounds.2.1 j (by simpa only [hpred] using hj)
  have hmultipliers : ∀ j ≤ N,
      ‖run.multiplier j ω‖ ≤ params.multiplierBound := by
    intro j hj
    exact hbounds.2.2 j (by simpa only [hpred] using hj)
  have hdescent :
      (∑ k ∈ Finset.Ico 1 N,
          (params.beta / 4) * ‖run.step k ω‖ ^ 2) ≤
        ∑ k ∈ Finset.Ico 1 N,
          ((run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω - run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω) +
            Base.lyapunovErrorConstant h params *
              (‖run.gradientError k ω‖ ^ 2 +
                ‖run.gradientError (k - 1) ω‖ ^ 2)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkBounds := Finset.mem_Ico.mp hk
    have hkPreviousLt : k - 1 < N := by omega
    have hkSuccLe : k + 1 ≤ N := by omega
    have hmultiplierPrefix : ∀ j ≤ k + 1,
        ‖run.multiplier j ω‖ ≤ params.multiplierBound := by
      intro j hj
      exact hmultipliers j (hj.trans hkSuccLe)
    have hpreviousEndpoint : k - 1 + 1 = k :=
      Nat.sub_add_cancel hkBounds.1
    have hone := Trajectory.lyapunov_descent_of_pathBounds run k hkBounds.1 ω
      (hsegments k hkBounds.2)
      (by simpa only [hpreviousEndpoint] using
        hsegments (k - 1) hkPreviousLt)
      (hsteps k hkBounds.2) (hsteps (k - 1) hkPreviousLt)
      hmultiplierPrefix
    linarith
  have htelescope :
      (∑ k ∈ Finset.Ico 1 N,
          (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω - run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω)) =
        run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound N ω := by
    have hendpointLeft : 1 + (N - 1) = N := by omega
    rw [Finset.sum_Ico_eq_sum_range]
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      hendpointLeft, hpred] using
      (Finset.sum_range_sub' (fun k ↦ run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω) (N - 1))
  -- Each current and predecessor error occurs at most once in its respective
  -- sum, hence at most twice after both sums are combined.
  have hcurrentSubset : Finset.Ico 1 N ⊆ Finset.range N := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hcurrentErrors :
      (∑ k ∈ Finset.Ico 1 N, ‖run.gradientError k ω‖ ^ 2) ≤
        ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hcurrentSubset
      (fun k _ _ ↦ sq_nonneg ‖run.gradientError k ω‖)
  have hpreviousErrorEq :
      (∑ k ∈ Finset.Ico 1 N, ‖run.gradientError (k - 1) ω‖ ^ 2) =
        ∑ j ∈ Finset.range (N - 1), ‖run.gradientError j ω‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hindex : 1 + j - 1 = j := by omega
    rw [hindex]
  have hpreviousSubset : Finset.range (N - 1) ⊆ Finset.range N := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hpreviousErrors :
      (∑ k ∈ Finset.Ico 1 N, ‖run.gradientError (k - 1) ω‖ ^ 2) ≤
        ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 := by
    rw [hpreviousErrorEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpreviousSubset
      (fun k _ _ ↦ sq_nonneg ‖run.gradientError k ω‖)
  have hadjacentErrors :
      (∑ k ∈ Finset.Ico 1 N,
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2)) ≤
        2 * ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 := by
    rw [Finset.sum_add_distrib]
    linarith
  rw [← Finset.mul_sum, Finset.sum_add_distrib, htelescope,
    ← Finset.mul_sum] at hdescent
  have herrorCoefficientNonneg : 0 ≤ Base.lyapunovErrorConstant h params :=
    (Base.lyapunovErrorConstant_pos h params).le
  have herrorContribution :=
    mul_le_mul_of_nonneg_left hadjacentErrors herrorCoefficientNonneg
  have hstepContributionNonneg :
      0 ≤ (params.beta / 4) *
        ∑ k ∈ Finset.Ico 1 N, ‖run.step k ω‖ ^ 2 := by positivity
  have hterminalLyapunov :
      run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound N ω ≤ run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω +
        2 * Base.lyapunovErrorConstant h params *
          ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 := by
    nlinarith
  -- Finish with the initial-potential bound and the terminal completion square.
  have hzeroLt : 0 < N := Nat.zero_lt_of_lt hN
  have hinitial := Trajectory.initial_pathwiseLyapunov_le run ω
    (hsegments 0 hzeroLt) (hsteps 0 hzeroLt)
    (hmultipliers 0 (Nat.zero_le N)) (hmultipliers 1 hN)
  have hterminal := Trajectory.objective_le_pathwiseLyapunov_add run N ω
    (hmultipliers N (Nat.le_refl N))
  rw [Base.deterministicObjectiveBound_def]
  linarith

/-- Survival through a positive finite prefix bounds
its pathwise primal-step energy by the initial allowance and active errors. -/
private lemma sumStepSq_le_of_survival
    (N : ℕ) (hN : 2 ≤ N)
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (hω : ω ∈ survivalEvent run X (N - 1)) :
    ∑ k ∈ Finset.range N, ‖run.step k ω‖ ^ 2 ≤
      Base.initialStepBound h params + Base.errorStepConstant h params *
        ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 := by
  -- Expose the complete fixed-path interface supplied by pre-exit localization.
  have hpred : N - 1 + 1 = N := by omega
  have hbounds := preExitPrefixBounds run X initial_mem h_region ω (N - 1) hω
  have hsegments : ∀ j < N,
      segment ℝ (run.point j ω) (run.point (j + 1) ω) ⊆ h.region := by
    intro j hj
    exact hbounds.1 j (by simpa only [hpred] using hj)
  have hsteps : ∀ j < N, ‖run.step j ω‖ ≤ params.delta := by
    intro j hj
    exact hbounds.2.1 j (by simpa only [hpred] using hj)
  have hmultipliers : ∀ j ≤ N,
      ‖run.multiplier j ω‖ ≤ params.multiplierBound := by
    intro j hj
    exact hbounds.2.2 j (by simpa only [hpred] using hj)
  have hdescent :
      (∑ k ∈ Finset.Ico 1 N,
          (params.beta / 4) * ‖run.step k ω‖ ^ 2) ≤
        ∑ k ∈ Finset.Ico 1 N,
          ((run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω - run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω) +
            Base.lyapunovErrorConstant h params *
              (‖run.gradientError k ω‖ ^ 2 +
                ‖run.gradientError (k - 1) ω‖ ^ 2)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkBounds := Finset.mem_Ico.mp hk
    have hkPreviousLt : k - 1 < N := by omega
    have hkSuccLe : k + 1 ≤ N := by omega
    have hmultiplierPrefix : ∀ j ≤ k + 1,
        ‖run.multiplier j ω‖ ≤ params.multiplierBound := by
      intro j hj
      exact hmultipliers j (hj.trans hkSuccLe)
    have hpreviousEndpoint : k - 1 + 1 = k :=
      Nat.sub_add_cancel hkBounds.1
    have hstepDescent := Trajectory.lyapunov_descent_of_pathBounds run k hkBounds.1 ω
      (hsegments k hkBounds.2)
      (by simpa only [hpreviousEndpoint] using
        hsegments (k - 1) hkPreviousLt)
      (hsteps k hkBounds.2) (hsteps (k - 1) hkPreviousLt)
      hmultiplierPrefix
    linarith
  have htelescope :
      (∑ k ∈ Finset.Ico 1 N,
          (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω - run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω)) =
        run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound N ω := by
    have hendpointLeft : 1 + (N - 1) = N := by omega
    have hendpointRight : N - 1 + 1 = N := by omega
    rw [Finset.sum_Ico_eq_sum_range]
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      hendpointLeft, hendpointRight] using
      (Finset.sum_range_sub' (fun k ↦ run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω) (N - 1))
  have hcurrentSubset : Finset.Ico 1 N ⊆ Finset.range N := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hcurrentErrors :
      (∑ k ∈ Finset.Ico 1 N, ‖run.gradientError k ω‖ ^ 2) ≤
        ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hcurrentSubset
      (fun k _ _ ↦ sq_nonneg ‖run.gradientError k ω‖)
  have hpreviousErrorEq :
      (∑ k ∈ Finset.Ico 1 N, ‖run.gradientError (k - 1) ω‖ ^ 2) =
        ∑ j ∈ Finset.range (N - 1), ‖run.gradientError j ω‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hindex : 1 + j - 1 = j := by omega
    rw [hindex]
  have hpreviousSubset : Finset.range (N - 1) ⊆ Finset.range N := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hpreviousErrors :
      (∑ k ∈ Finset.Ico 1 N, ‖run.gradientError (k - 1) ω‖ ^ 2) ≤
        ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 := by
    rw [hpreviousErrorEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpreviousSubset
      (fun k _ _ ↦ sq_nonneg ‖run.gradientError k ω‖)
  have hadjacentErrors :
      (∑ k ∈ Finset.Ico 1 N,
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2)) ≤
        2 * ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 := by
    rw [Finset.sum_add_distrib]
    linarith
  rw [← Finset.mul_sum, Finset.sum_add_distrib, htelescope,
    ← Finset.mul_sum] at hdescent
  have hOne : 1 ≤ N := by omega
  have hzeroLt : 0 < N := by omega
  have hterminalPrevious : N - 1 < N := by omega
  have hterminalEndpoint : N - 1 + 1 = N := Nat.sub_add_cancel hOne
  have hlower := Trajectory.pathwiseLyapunov_lowerBound_of_pathBounds run N hOne ω
    (by simpa only [hterminalEndpoint] using
      hsegments (N - 1) hterminalPrevious)
    (hmultipliers N (Nat.le_refl N))
  have herrorCoefficientNonneg : 0 ≤ Base.lyapunovErrorConstant h params :=
    (Base.lyapunovErrorConstant_pos h params).le
  have herrorContribution :=
    mul_le_mul_of_nonneg_left hadjacentErrors herrorCoefficientNonneg
  have henergy :
      (params.beta / 4) *
          (∑ k ∈ Finset.Ico 1 N, ‖run.step k ω‖ ^ 2) ≤
        run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) +
          2 * Base.lyapunovErrorConstant h params *
            ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 := by
    nlinarith
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hscalingNonneg : 0 ≤ 4 / (params.beta : ℝ) := by positivity
  have hsumIco :
      (∑ k ∈ Finset.Ico 1 N, ‖run.step k ω‖ ^ 2) ≤
        4 * (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)) / params.beta +
          (8 * Base.lyapunovErrorConstant h params / params.beta) *
            ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 := by
    calc
      (∑ k ∈ Finset.Ico 1 N, ‖run.step k ω‖ ^ 2) =
          (4 / params.beta) *
            ((params.beta / 4) *
              ∑ k ∈ Finset.Ico 1 N, ‖run.step k ω‖ ^ 2) := by
        field_simp [hbeta.ne']
      _ ≤ (4 / params.beta) *
          (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) +
            2 * Base.lyapunovErrorConstant h params *
              ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left henergy hscalingNonneg
      _ = 4 * (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)) /
            params.beta +
          (8 * Base.lyapunovErrorConstant h params / params.beta) *
            ∑ k ∈ Finset.range N, ‖run.gradientError k ω‖ ^ 2 := by ring
  have hupper := Trajectory.initial_pathwiseLyapunov_le run ω
    (hsegments 0 hzeroLt) (hsteps 0 hzeroLt)
    (hmultipliers 0 (Nat.zero_le N)) (hmultipliers 1 hOne)
  have hgap := sub_le_sub_right hupper ((lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho))
  have hgapScaled := mul_le_mul_of_nonneg_left hgap hscalingNonneg
  have hgapScaledNormalized :
      4 * (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)) / params.beta ≤
        4 * (Base.initialPotentialBound h params -
          (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)) / params.beta := by
    calc
      4 * (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)) / params.beta =
          (4 / params.beta) *
            (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)) := by ring
      _ ≤ (4 / params.beta) *
          (Base.initialPotentialBound h params -
            (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)) := hgapScaled
      _ = 4 * (Base.initialPotentialBound h params -
          (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)) / params.beta := by ring
  have hstepZeroSq :
      ‖run.step 0 ω‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 (hsteps 0 hzeroLt)
  have hdecomposition :
      (∑ k ∈ Finset.range N, ‖run.step k ω‖ ^ 2) =
        ‖run.step 0 ω‖ ^ 2 +
          ∑ k ∈ Finset.Ico 1 N, ‖run.step k ω‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sub _ hOne]
    simp
  rw [hdecomposition, Base.initialStepBound_def, Base.errorStepConstant_def]
  linarith

/-- The real-valued active primal-step energy through a
finite localization horizon. -/
private noncomputable def activeStepEnergyReal
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K,
    (survivalEvent run X k).indicator
      (fun ω' ↦ ‖run.step k ω'‖ ^ 2) ω

/-- Every sample path's active step energy is controlled
by the initial allowance and its active projected-gradient errors. -/
private lemma activeStepEnergyReal_le
    (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X) (ω : Ω) :
    activeStepEnergyReal run X K ω ≤
      Base.initialStepBound h params +
        Base.errorStepConstant h params * activeErrorEnergyReal run X K ω := by
  -- Normalize both indicator sums to the single active prefix selected by the
  -- hitting time interface.
  have hKone : 1 ≤ K := by omega
  have hprefix := activePrefixLength_spec run X K hKone ω
  rw [activeStepEnergyReal,
    activePrefixSum_eq run X K hKone ω (fun k ω' ↦ ‖run.step k ω'‖ ^ 2),
    activeErrorEnergyReal,
    activePrefixSum_eq run X K hKone ω
      (fun k ω' ↦ ‖run.gradientError k ω'‖ ^ 2)]
  by_cases hprefixTwo : 2 ≤ activePrefixLength run X K ω
  · have hlastLtK : activePrefixLength run X K ω - 1 < K := by omega
    have hsurvival :
        ω ∈ survivalEvent run X (activePrefixLength run X K ω - 1) :=
      (hprefix.2.2 _ hlastLtK).mp (by omega)
    exact sumStepSq_le_of_survival (activePrefixLength run X K ω)
      hprefixTwo X initial_mem run h_region ω hsurvival
  · have hprefixEq : activePrefixLength run X K ω = 1 := by omega
    rw [hprefixEq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hzeroActive : ω ∈ survivalEvent run X 0 :=
      (hprefix.2.2 0 (by omega)).mp (by omega)
    have hstep := preExitStepNorm_le run X initial_mem h_region ω 0 hzeroActive
    have hstepSq : ‖run.step 0 ω‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstep
    have hgap := initialPotentialGap_nonneg X initial_mem h_region
    have hcoefficient : 0 ≤ Base.errorStepConstant h params :=
      (errorStepConstant_pos (h := h) (params := params)).le
    have herrorNonneg : 0 ≤ ‖run.gradientError 0 ω‖ ^ 2 := sq_nonneg _
    have hgapContribution :
        0 ≤ 4 * (Base.initialPotentialBound h params -
          (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)) / params.beta := by
      positivity
    have herrorContribution :
        0 ≤ Base.errorStepConstant h params * ‖run.gradientError 0 ω‖ ^ 2 :=
      mul_nonneg hcoefficient herrorNonneg
    rw [Base.initialStepBound_def]
    linarith

/-- Integration of the active-prefix estimate gives the
first stopped step/error coupling inequality. -/
private lemma stoppedStepEnergy_le
    (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X) :
    stoppedStepEnergy run X K ≤
      Base.initialStepBound h params +
        Base.errorStepConstant h params * stoppedErrorEnergy run X K := by
  -- Each indicator term is integrable on the null-measurable survival event.
  have hstepTerm (k : ℕ) : Integrable
      ((survivalEvent run X k).indicator
        (fun ω ↦ ‖run.step k ω‖ ^ 2)) ℙ :=
    (integrableOn_stepSquare_preExit run X hX initial_mem h_region k).integrable_indicator₀
      (nullMeasurableSet_survivalEvent run X hX k)
  have herrorTerm (k : ℕ) : Integrable
      ((survivalEvent run X k).indicator
        (fun ω ↦ ‖run.gradientError k ω‖ ^ 2)) ℙ :=
    (integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k).integrable_indicator₀
      (nullMeasurableSet_survivalEvent run X hX k)
  have hstepIntegrable : Integrable (activeStepEnergyReal run X K) ℙ := by
    unfold activeStepEnergyReal
    exact integrable_finsetSum (Finset.range K) fun k _hk ↦ hstepTerm k
  have herrorIntegrable : Integrable (activeErrorEnergyReal run X K) ℙ := by
    unfold activeErrorEnergyReal
    exact integrable_finsetSum (Finset.range K) fun k _hk ↦ herrorTerm k
  have hstepIntegral :
      (∫ ω, activeStepEnergyReal run X K ω ∂ℙ) =
        stoppedStepEnergy run X K := by
    unfold activeStepEnergyReal stoppedStepEnergy
    rw [integral_finsetSum (Finset.range K) (fun k _hk ↦ hstepTerm k)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_indicator₀ (nullMeasurableSet_survivalEvent run X hX k)]
  have herrorIntegral :
      (∫ ω, activeErrorEnergyReal run X K ω ∂ℙ) =
        stoppedErrorEnergy run X K := by
    unfold activeErrorEnergyReal stoppedErrorEnergy
    rw [integral_finsetSum (Finset.range K) (fun k _hk ↦ herrorTerm k)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_indicator₀ (nullMeasurableSet_survivalEvent run X hX k)]
  have hrhsIntegrable : Integrable
      (fun ω ↦ Base.initialStepBound h params +
        Base.errorStepConstant h params * activeErrorEnergyReal run X K ω) ℙ :=
    (integrable_const _).add
      (herrorIntegrable.const_mul (Base.errorStepConstant h params))
  -- Integrate the pathwise inequality and identify the two finite sums.
  calc
    stoppedStepEnergy run X K =
        ∫ ω, activeStepEnergyReal run X K ω ∂ℙ := hstepIntegral.symm
    _ ≤ ∫ ω, (Base.initialStepBound h params +
        Base.errorStepConstant h params * activeErrorEnergyReal run X K ω) ∂ℙ :=
      integral_mono hstepIntegrable hrhsIntegrable
        (activeStepEnergyReal_le K hK X initial_mem run h_region)
    _ = Base.initialStepBound h params +
        Base.errorStepConstant h params * stoppedErrorEnergy run X K := by
      rw [integral_add (integrable_const _)
          (herrorIntegrable.const_mul (Base.errorStepConstant h params)),
        integral_const_mul, integral_const, Measure.real, measure_univ,
        ENNReal.toReal_one, one_smul, herrorIntegral]

/-- The state entering a localized batch consists of
its active flag, two consecutive points, multiplier, and preceding raw estimate. -/
private abbrev LocalizedPreBatchState :=
  ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)

/-- The next localization flag remains active exactly
when the preceding flag is active and the new point lies in the region. -/
private noncomputable def canonicalActiveFlag
    (X : Set (EuclideanSpace ℝ (Fin n))) (active : ℝ)
    (point : EuclideanSpace ℝ (Fin n)) : ℝ :=
  @ite ℝ (active = 1 ∧ point ∈ X) (Classical.propDecidable _) 1 0

/-- The localization-flag update is measurable for a
measurable localization region. -/
private lemma measurable_canonicalActiveFlag (hX : MeasurableSet X) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦
      canonicalActiveFlag X z.1 z.2) := by
  -- Membership and equality define the measurable active branch.
  classical
  unfold canonicalActiveFlag
  apply Measurable.ite
  · exact ((measurableSet_singleton (1 : ℝ)).preimage measurable_fst).inter
      (hX.preimage measurable_snd)
  · exact measurable_const
  · exact measurable_const

/-- The clipped estimate component is obtained from the
explicit raw-estimate transition. -/
private noncomputable def canonicalClippedEstimateAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ)
    (z : LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin n) :=
  SPIDER.clip h.gradientBound
    (LALM.FiniteStopped.rawEstimateAt oracle Q B b k z.1.2.1 z.1.2.2.1
      z.1.2.2.2.2 z.2)

/-- The clipped-estimate component is measurable. -/
private lemma measurable_canonicalClippedEstimateAt (k : ℕ) :
    Measurable (canonicalClippedEstimateAt h oracle Q B b k) := by
  -- Measurable clipping follows the measurable raw-estimate transition.
  unfold canonicalClippedEstimateAt
  exact (SPIDER.measurable_clip h.gradientBound).comp
    (LALM.FiniteStopped.measurable_rawEstimateAt oracle Q B b k)

/-- The canonical model input groups the current point,
clipped estimate, and multiplier in the solver's argument order. -/
private noncomputable def canonicalModelInputAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ)
    (z : LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (z.1.2.1, canonicalClippedEstimateAt h oracle Q B b k z,
    z.1.2.2.2.1)

/-- The grouped canonical model input is measurable. -/
private lemma measurable_canonicalModelInputAt (k : ℕ) :
    Measurable (canonicalModelInputAt h oracle Q B b k) := by
  -- Assemble the three measurable model inputs in their canonical order.
  unfold canonicalModelInputAt
  have hpoint : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.1) := by
    fun_prop
  have hmultiplier : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.2.2.1) := by
    fun_prop
  exact hpoint.prodMk
    ((measurable_canonicalClippedEstimateAt k).prodMk hmultiplier)

/-- The canonical step component applies the explicit
model solver to the grouped pre-batch model input. -/
private noncomputable def canonicalStepAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+) (k : ℕ) :
    LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) →
      EuclideanSpace ℝ (Fin n) :=
  LALM.Run.modelStepExtension h params.rho params.beta ∘
      canonicalModelInputAt h oracle Q B b k

/-- The canonical step component is measurable in the
pre-batch state and current batch. -/
private lemma measurable_canonicalStepAt (k : ℕ) :
    Measurable (canonicalStepAt h oracle params Q B b k) := by
  -- The definition is deliberately a literal composition of the two
  -- measurable interfaces.
  unfold canonicalStepAt
  exact (LALM.Run.measurable_modelStepExtension h params.rho params.beta
    params.spec.1.2.2.1 params.spec.1.2.1).comp
      (measurable_canonicalModelInputAt k)

/-- The canonical next point adds the explicit model
step to the current point. -/
private noncomputable def canonicalNextPointAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+) (k : ℕ)
    (z : LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin n) :=
  z.1.2.1 + canonicalStepAt h oracle params Q B b k z

/-- The canonical next-point component is measurable. -/
private lemma measurable_canonicalNextPointAt (k : ℕ) :
    Measurable (canonicalNextPointAt h oracle params Q B b k) := by
  -- Addition combines the measurable current point and canonical step.
  unfold canonicalNextPointAt
  have hpoint : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.1) := by
    fun_prop
  exact hpoint.add (measurable_canonicalStepAt k)

/-- The canonical next multiplier applies the LALM
dual update at the canonical next point. -/
private noncomputable def canonicalNextMultiplierAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+) (k : ℕ)
    (z : LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin m) :=
  z.1.2.2.2.1 + (params.toAdmissibleParameters.rho : ℝ) •
    h.constraintExtension (canonicalNextPointAt h oracle params Q B b k z)

/-- The canonical next-multiplier component is
measurable. -/
private lemma measurable_canonicalNextMultiplierAt (k : ℕ) :
    Measurable (canonicalNextMultiplierAt h oracle params Q B b k) := by
  -- Compose the measurable next point with the global measurable constraint
  -- extension and the dual affine update.
  unfold canonicalNextMultiplierAt
  have hmultiplier : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.2.2.1) := by
    fun_prop
  exact hmultiplier.add
    ((h.measurable_constraintExtension.comp
      (measurable_canonicalNextPointAt k)).const_smul (params.rho : ℝ))

/-- One fresh batch advances the explicit numerical
state and its localization flag. -/
private noncomputable def canonicalLocalizedTransition
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ)) :
    LocalizedPreBatchState (n := n) (m := m) :=
  let nextActive := canonicalActiveFlag X z.1.1
    (canonicalNextPointAt h oracle params Q B b k z)
  @ite (LocalizedPreBatchState (n := n) (m := m)) (nextActive = 1)
    (Classical.propDecidable _)
    (nextActive, canonicalNextPointAt h oracle params Q B b k z, z.1.2.1,
      canonicalNextMultiplierAt h oracle params Q B b k z,
      LALM.FiniteStopped.rawEstimateAt oracle Q B b k z.1.2.1 z.1.2.2.1
        z.1.2.2.2.2 z.2)
    0

/-- The explicit localized transition is measurable in
the preceding state and fresh batch. -/
private lemma measurable_canonicalLocalizedTransition
    (hX : MeasurableSet X) (k : ℕ) :
    Measurable (canonicalLocalizedTransition h oracle params Q B b X k) := by
  -- The named transition pays for projection normalization once, leaving the
  -- recursive measurability proof as a single composition.
  unfold canonicalLocalizedTransition
  have hactive : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.1) := by
    fun_prop
  have hpoint : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.1) := by
    fun_prop
  have hraw := LALM.FiniteStopped.measurable_rawEstimateAt oracle Q B b k
  have hnextPoint := measurable_canonicalNextPointAt
    (h := h) (oracle := oracle) (params := params) (Q := Q) (B := B) (b := b) k
  have hnextMultiplier := measurable_canonicalNextMultiplierAt
    (h := h) (oracle := oracle) (params := params) (Q := Q) (B := B) (b := b) k
  have hnextActive : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
        canonicalActiveFlag X z.1.1
          (canonicalNextPointAt h oracle params Q B b k z)) :=
    (measurable_canonicalActiveFlag hX).comp (hactive.prodMk hnextPoint)
  -- Assemble the five fields on the active branch and freeze all numerical
  -- data after the first failed localization test.
  apply Measurable.ite
  · exact (measurableSet_singleton (1 : ℝ)).preimage hnextActive
  · exact hnextActive.prodMk
      (hnextPoint.prodMk (hpoint.prodMk (hnextMultiplier.prodMk hraw)))
  · exact measurable_const

/-- The localized pre-batch state is recursively
generated from exactly the batches preceding its index. -/
private noncomputable def canonicalLocalizedPreBatchState
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    (k : ℕ) → ((Fin k) → ℕ → Ξ) →
      LocalizedPreBatchState (n := n) (m := m)
  | 0, _ => (1, x₀, x₀, multiplier₀, 0)
  | k + 1, samples =>
      canonicalLocalizedTransition h oracle params Q B b X k
        (canonicalLocalizedPreBatchState h oracle params Q B b X k
          (fun t i ↦ samples t.castSucc i), samples (Fin.last k))

/-- The canonical localized state is measurable as a
function of its finite history of preceding batches. -/
private lemma measurable_canonicalLocalizedPreBatchState
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) (k : ℕ) :
    Measurable (canonicalLocalizedPreBatchState h oracle params Q B b X k) := by
  -- Inductively compose the measurable transition with the restriction to the
  -- preceding history and the last batch projection.
  induction k with
  | zero =>
      simpa only [canonicalLocalizedPreBatchState] using
        (measurable_const : Measurable (fun _ : (Fin 0 → ℕ → Ξ) ↦
          ((1, x₀, x₀, multiplier₀, 0) :
            LocalizedPreBatchState (n := n) (m := m))))
  | succ k ih =>
      let restrictHistory : (Fin (k + 1) → ℕ → Ξ) → Fin k → ℕ → Ξ :=
        fun samples t i ↦ samples t.castSucc i
      have hrestrictHistory : Measurable restrictHistory := by
        apply Measurable.of_eval
        intro t
        apply Measurable.of_eval
        intro i
        exact (measurable_pi_apply i).comp (measurable_pi_apply t.castSucc)
      have hstate : Measurable (fun samples ↦
          canonicalLocalizedPreBatchState h oracle params Q B b X k
            (restrictHistory samples)) :=
        ih.comp hrestrictHistory
      have hbatch : Measurable (fun samples : Fin (k + 1) → ℕ → Ξ ↦
          samples (Fin.last k)) := measurable_pi_apply (Fin.last k)
      -- Apply the standalone measurable transition to the measurable history
      -- restriction and last batch.
      simpa only [canonicalLocalizedPreBatchState, restrictHistory,
        Function.comp_def] using
        (measurable_canonicalLocalizedTransition (h := h) (oracle := oracle)
          (params := params) (Q := Q) (B := B) (b := b) hX k).comp
            (hstate.prodMk hbatch)

/-- The canonical raw transition reproduces the stored
SPIDER raw estimate on every sample path. -/
private lemma canonicalRawEstimateAt_apply_samples
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (omega : Ω) :
    LALM.FiniteStopped.rawEstimateAt oracle Q B b k (run.point k omega)
        (run.point (k - 1) omega)
        (if k = 0 then 0 else
          SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) omega)
        (fun i ↦ run.sample k i omega) =
      SPIDER.rawEstimate oracle run.point run.sample Q B b k omega := by
  -- The two branches are exactly the public refresh and update equations.
  by_cases hrefresh : k % Q = 0
  · rw [LALM.FiniteStopped.rawEstimateAt_of_refresh oracle Q B b k _ _ _ _ hrefresh,
      SPIDER.rawEstimate_of_refresh oracle run.point run.sample Q B b k omega hrefresh]
  · have hkPositive : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro hkZero
      apply hrefresh
      simp only [hkZero, Nat.zero_mod]
    have hkPredSucc : k - 1 + 1 = k := by omega
    have hnonrefreshPred : (k - 1 + 1) % Q ≠ 0 := by
      simpa only [hkPredSucc] using hrefresh
    rw [LALM.FiniteStopped.rawEstimateAt_of_not_refresh oracle Q B b k _ _ _ _ hrefresh,
      ite_eq_right (ne_of_gt hkPositive),
      ← hkPredSucc,
      SPIDER.rawEstimate_of_update oracle run.point run.sample Q B b (k - 1) omega
        hnonrefreshPred]
    simp only [hkPredSucc]

/-- Survival at a successor horizon is previous
survival together with membership of the new point in the localization set. -/
private lemma mem_survivalEvent_succ_iff
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) (omega : Ω) :
    omega ∈ survivalEvent run X (k + 1) ↔
      omega ∈ survivalEvent run X k ∧ run.point (k + 1) omega ∈ X := by
  -- Split the interval `1, ..., k + 1` at its last index.
  rw [mem_survivalEvent, mem_survivalEvent]
  constructor
  · intro hsurvival
    constructor
    · intro j hj
      rcases hj with ⟨hjOne, hjTop⟩
      exact hsurvival j ⟨hjOne, Nat.le.step hjTop⟩
    · exact hsurvival (k + 1) ⟨Nat.succ_pos k, le_rfl⟩
  · rintro ⟨hprevious, hlast⟩ j hj
    rcases hj with ⟨hjOne, hjTop⟩
    by_cases hjPrevious : j ≤ k
    · exact hprevious j ⟨hjOne, hjPrevious⟩
    · have hjLast : j = k + 1 := by omega
      simpa only [hjLast] using hlast

/-- Survival through horizon zero is automatic. -/
private lemma mem_survivalEvent_zero
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (omega : Ω) :
    omega ∈ survivalEvent run X 0 := by
  -- The defining interval from one through zero is empty.
  rw [mem_survivalEvent]
  intro j hj
  rcases hj with ⟨hjOne, hjZero⟩
  omega

/-- The actual localized pre-batch state packages the
survival indicator with the numerical state fixed before the fresh batch. -/
private noncomputable def localizedPreBatchState
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) (omega : Ω) :
    LocalizedPreBatchState (n := n) (m := m) :=
  (survivalEvent run X k).indicator
    (fun omega ↦
      ((1 : ℝ), run.point k omega, run.point (k - 1) omega,
        run.multiplier k omega,
        if k = 0 then 0 else
          SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) omega)) omega

/-- Evaluating the canonical recursion on the run's
sample history gives its actual localized pre-batch state. -/
private lemma canonicalLocalizedPreBatchState_apply_samples
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ) (omega : Ω) :
    canonicalLocalizedPreBatchState h oracle params Q B b X k
        (fun t i ↦ run.sample t i omega) =
      localizedPreBatchState run X k omega := by
  -- The canonical recursion agrees with the run while active and freezes all
  -- numerical fields after the first failed localization test.
  classical
  induction k with
  | zero =>
      rw [canonicalLocalizedPreBatchState, localizedPreBatchState]
      rw [Set.indicator_of_mem (mem_survivalEvent_zero run X omega)]
      rw [run.point_zero, run.multiplier_zero]
      simp only [Nat.zero_sub]
      simp only [ite_true]
  | succ k ih =>
      have hprevious :
          canonicalLocalizedPreBatchState h oracle params Q B b X k
              (fun t i ↦ run.sample t i omega) =
            localizedPreBatchState run X k omega := ih
      by_cases hsurvival : omega ∈ survivalEvent run X k
      · have hsegment := preExitSegment run X initial_mem h_region omega k hsurvival
        have hcurrentRegion : run.point k omega ∈ h.region :=
          hsegment (left_mem_segment ℝ _ _)
        have hnextRegion : run.point (k + 1) omega ∈ h.region :=
          hsegment (right_mem_segment ℝ _ _)
        have hraw := canonicalRawEstimateAt_apply_samples run k omega
        have hrawStep :
            LALM.Run.modelStep c params.rho params.beta (run.point k omega)
                (SPIDER.clip h.gradientBound
                  (SPIDER.rawEstimate oracle run.point run.sample Q B b k omega))
                (run.multiplier k omega) = run.step k omega := by
          simpa only [SPIDER.estimate_apply] using
            LALM.Run.modelStep_eq_of_minimizes c params.rho params.beta
              (run.point k omega)
              (SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k omega)
              (run.multiplier k omega) (run.step k omega)
              params.spec.1.2.2.1 params.spec.1.2.1 (run.minimizes_step k omega)
        have hstep :
            LALM.Run.modelStepExtension h params.rho params.beta
                (run.point k omega,
                  SPIDER.clip h.gradientBound
                    (SPIDER.rawEstimate oracle run.point run.sample Q B b k omega),
                  run.multiplier k omega) = run.step k omega := by
          rw [LALM.Run.modelStepExtension_eq h params.rho params.beta hcurrentRegion]
          exact hrawStep
        have hconstraint := h.constraintExtension_eq hnextRegion
        have hmultiplier :
            run.multiplier (k + 1) omega = run.multiplier k omega +
              (params.toAdmissibleParameters.rho : ℝ) •
                c (run.point (k + 1) omega) := by
          simpa only [Base.positivePenaltyParameters_rho] using
            run.multiplier_succ k omega
        by_cases hnext : run.point (k + 1) omega ∈ X
        · have hsuccessor : omega ∈ survivalEvent run X (k + 1) :=
            (mem_survivalEvent_succ_iff run X k omega).2 ⟨hsurvival, hnext⟩
          rw [canonicalLocalizedPreBatchState, canonicalLocalizedTransition]
          simp only [Fin.val_castSucc, Fin.val_last, hprevious,
            localizedPreBatchState, Set.indicator_of_mem hsurvival,
            canonicalNextMultiplierAt, canonicalNextPointAt, canonicalStepAt,
            canonicalModelInputAt, canonicalClippedEstimateAt, Function.comp_apply,
            hraw, hstep, ← run.point_succ k omega, hconstraint, ← hmultiplier,
            canonicalActiveFlag, hnext, and_self, ite_true,
            Set.indicator_of_mem hsuccessor, Nat.succ_ne_zero, ite_false,
            Nat.add_sub_cancel]
        · have hsuccessor : omega ∉ survivalEvent run X (k + 1) := by
            intro hmem
            exact hnext ((mem_survivalEvent_succ_iff run X k omega).1 hmem).2
          rw [canonicalLocalizedPreBatchState, canonicalLocalizedTransition]
          simp only [Fin.val_castSucc, Fin.val_last, hprevious,
            localizedPreBatchState, Set.indicator_of_mem hsurvival,
            canonicalNextMultiplierAt, canonicalNextPointAt, canonicalStepAt,
            canonicalModelInputAt, canonicalClippedEstimateAt, Function.comp_apply,
            hraw, hstep, ← run.point_succ k omega, canonicalActiveFlag, hnext,
            and_false, ite_false, Set.indicator_of_notMem hsuccessor]
          simp
      · have hsuccessor : omega ∉ survivalEvent run X (k + 1) := by
          intro hmem
          exact hsurvival ((mem_survivalEvent_succ_iff run X k omega).1 hmem).1
        rw [canonicalLocalizedPreBatchState, canonicalLocalizedTransition]
        simp only [Fin.val_castSucc, Fin.val_last, hprevious,
          localizedPreBatchState, Set.indicator_of_notMem hsurvival,
          Set.indicator_of_notMem hsuccessor]
        simp [canonicalActiveFlag]

/-- Each oracle-sample coordinate has a canonical
measurable version. -/
private noncomputable def measurableSampleCoordinate
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (ki : ℕ × ℕ) : Ω → Ξ :=
  (run.hasLaw_sample ki.1 ki.2).aemeasurable.mk
    (run.sample ki.1 ki.2)

/-- The canonical version of every sample coordinate
is measurable. -/
private lemma measurable_measurableSampleCoordinate
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (ki : ℕ × ℕ) : Measurable (measurableSampleCoordinate run ki) := by
  -- This is the defining property of the measurable modification.
  exact (run.hasLaw_sample ki.1 ki.2).aemeasurable.measurable_mk

/-- Each canonical measurable coordinate agrees almost
everywhere with the corresponding run sample. -/
private lemma measurableSampleCoordinate_ae_eq
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (ki : ℕ × ℕ) :
    measurableSampleCoordinate run ki =ᵐ[ℙ] run.sample ki.1 ki.2 := by
  -- Orient the standard modification identity toward the original sample.
  exact (run.hasLaw_sample ki.1 ki.2).aemeasurable.ae_eq_mk.symm

/-- Measurable modification preserves mutual
independence of the full sample-coordinate family. -/
private lemma iIndepFun_measurableSampleCoordinate
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) :
    ProbabilityTheory.iIndepFun
      (fun ki : ℕ × ℕ ↦ measurableSampleCoordinate run ki) ℙ := by
  -- Transfer independence coordinatewise along almost-everywhere equality.
  exact ProbabilityTheory.iIndepFun.congr
    (fun ki ↦ (measurableSampleCoordinate_ae_eq run ki).symm)
    run.independent_sample

/-- The sigma-algebra of one measurable sample
coordinate is its codomain sigma-algebra pulled back to the sample space. -/
private noncomputable abbrev sampleCoordinateSigma
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (ki : ℕ × ℕ) : MeasurableSpace Ω :=
  (inferInstance : MeasurableSpace Ξ).comap
    (measurableSampleCoordinate run ki)

/-- Every measurable coordinate sigma-algebra lies
below the ambient sample-space sigma-algebra. -/
private lemma sampleCoordinateSigma_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (ki : ℕ × ℕ) :
    sampleCoordinateSigma run ki ≤ (inferInstance : MeasurableSpace Ω) := by
  -- Ambient measurability is precisely the required comap inequality.
  unfold sampleCoordinateSigma
  exact (measurable_measurableSampleCoordinate run ki).comap_le

/-- The measurable coordinate sigma-algebras are
mutually independent. -/
private lemma iIndep_sampleCoordinateSigma
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) :
    ProbabilityTheory.iIndep (fun ki : ℕ × ℕ ↦
      sampleCoordinateSigma run ki) ℙ := by
  -- Independence of functions is independence of their pulled-back spaces.
  simpa only [sampleCoordinateSigma] using
    (iIndepFun_measurableSampleCoordinate run).iIndep

/-- Indices with time strictly before `k`. -/
private def pastSampleIndexSet (k : ℕ) : Set (ℕ × ℕ) :=
  {ki | ki.1 < k}

/-- All indices in the batch at time `k`. -/
private def currentSampleIndexSet (k : ℕ) : Set (ℕ × ℕ) :=
  {ki | ki.1 = k}

/-- Past and current-batch sample indices are
disjoint. -/
private lemma pastSampleIndexSet_disjoint_currentSampleIndexSet (k : ℕ) :
    Disjoint (pastSampleIndexSet k) (currentSampleIndexSet k) := by
  -- Their first coordinates would otherwise be both below and equal to `k`.
  rw [Set.disjoint_left]
  rintro ⟨t, i⟩ htPast htCurrent
  simp only [pastSampleIndexSet, Set.mem_ofPred_eq] at htPast
  simp only [currentSampleIndexSet, Set.mem_ofPred_eq] at htCurrent
  omega

/-- The past-sample sigma-algebra is generated by all
coordinates whose time is strictly before `k`. -/
private noncomputable abbrev pastSampleSigma
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ ki ∈ pastSampleIndexSet k, sampleCoordinateSigma run ki

/-- The current-batch sigma-algebra is generated by all
sample coordinates at time `k`. -/
private noncomputable abbrev currentSampleSigma
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ ki ∈ currentSampleIndexSet k, sampleCoordinateSigma run ki

/-- The measurable finite history contains all
modified sample batches strictly before `k`. -/
private noncomputable def measurablePastSampleHistory
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    Ω → Fin k → ℕ → Ξ :=
  fun omega t i ↦ measurableSampleCoordinate run (t, i) omega

/-- The measurable current batch contains every
modified coordinate at time `k`. -/
private noncomputable def measurableCurrentSampleBatch
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    Ω → ℕ → Ξ :=
  fun omega i ↦ measurableSampleCoordinate run (k, i) omega

/-- The modified finite history is measurable with
respect to the sigma-algebra generated by past sample coordinates. -/
private lemma measurable_measurablePastSampleHistory
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    Measurable[pastSampleSigma run k] (measurablePastSampleHistory run k) := by
  -- Expand the two function-space comaps; every coordinate is one generator
  -- of the past sigma-algebra.
  apply Measurable.of_comap_le
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro i
  have hmem : ((t : ℕ), i) ∈ pastSampleIndexSet k := by
    simp only [pastSampleIndexSet, Set.mem_ofPred_eq]
    exact t.isLt
  unfold measurablePastSampleHistory pastSampleSigma sampleCoordinateSigma
  exact le_iSup_of_le ((t : ℕ), i) (le_iSup_of_le hmem le_rfl)

/-- The modified current batch is measurable with
respect to the sigma-algebra generated at time `k`. -/
private lemma measurable_measurableCurrentSampleBatch
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    Measurable[currentSampleSigma run k]
      (measurableCurrentSampleBatch run k) := by
  -- Expand the function-space comap; every coordinate is one generator of the
  -- current-batch sigma-algebra.
  apply Measurable.of_comap_le
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro i
  have hmem : (k, i) ∈ currentSampleIndexSet k := by
    simp only [currentSampleIndexSet, Set.mem_ofPred_eq]
  unfold measurableCurrentSampleBatch currentSampleSigma sampleCoordinateSigma
  exact le_iSup_of_le (k, i) (le_iSup_of_le hmem le_rfl)

/-- The modified past history agrees almost everywhere
with the run's actual finite sample history. -/
private lemma measurablePastSampleHistory_ae_eq
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    measurablePastSampleHistory run k =ᵐ[ℙ]
      (fun omega t i ↦ run.sample t i omega) := by
  -- Countability of `Fin k` and `ℕ` combines all coordinatewise identities.
  have hall : ∀ᵐ omega ∂ℙ, ∀ t : Fin k, ∀ i : ℕ,
      measurableSampleCoordinate run (t, i) omega =
        run.sample t i omega :=
    ae_all_iff.mpr (fun t ↦ ae_all_iff.mpr (fun i ↦
      measurableSampleCoordinate_ae_eq run (t, i)))
  filter_upwards [hall] with omega homega
  funext t i
  exact homega t i

/-- The modified current batch agrees almost everywhere
with the run's actual batch at time `k`. -/
private lemma measurableCurrentSampleBatch_ae_eq
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    measurableCurrentSampleBatch run k =ᵐ[ℙ]
      (fun omega i ↦ run.sample k i omega) := by
  -- Countability of the batch index combines all coordinatewise identities.
  have hall : ∀ᵐ omega ∂ℙ, ∀ i : ℕ,
      measurableSampleCoordinate run (k, i) omega =
        run.sample k i omega :=
    ae_all_iff.mpr (fun i ↦ measurableSampleCoordinate_ae_eq run (k, i))
  filter_upwards [hall] with omega homega
  funext i
  exact homega i

/-- The measurable past history is independent of the
measurable current batch. -/
private lemma indepFun_measurablePastHistory_currentBatch
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    ProbabilityTheory.IndepFun (measurablePastSampleHistory run k)
      (measurableCurrentSampleBatch run k) ℙ := by
  -- Group the mutually independent coordinate sigma-algebras along the
  -- disjoint past/current partition.
  have hgrouped : ProbabilityTheory.Indep (pastSampleSigma run k)
      (currentSampleSigma run k) ℙ := by
    unfold pastSampleSigma currentSampleSigma
    exact ProbabilityTheory.indep_iSup_of_disjoint
      (sampleCoordinateSigma_le run)
      (iIndep_sampleCoordinateSigma run)
      (pastSampleIndexSet_disjoint_currentSampleIndexSet k)
  -- The two history maps generate sub-sigma-algebras of the grouped spaces.
  unfold ProbabilityTheory.IndepFun
  exact ProbabilityTheory.indep_of_indep_of_le hgrouped
    (measurable_measurablePastSampleHistory run k).comap_le
    (measurable_measurableCurrentSampleBatch run k).comap_le

/-- The localized pre-batch state, including its
survival flag, is independent of the fresh oracle batch. -/
private lemma indepFun_localizedPreBatchState_freshBatch
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ) :
    ProbabilityTheory.IndepFun (localizedPreBatchState run X k)
      (fun omega i ↦ run.sample k i omega) ℙ := by
  -- First transport grouped independence through the measurable recursive
  -- state while leaving the current batch unchanged.
  have hindependent : ProbabilityTheory.IndepFun
      (canonicalLocalizedPreBatchState h oracle params Q B b X k ∘
        measurablePastSampleHistory run k)
      (id ∘ measurableCurrentSampleBatch run k) ℙ :=
    (indepFun_measurablePastHistory_currentBatch run k).comp
      (measurable_canonicalLocalizedPreBatchState X hX k) measurable_id
  have hstateAE :
      canonicalLocalizedPreBatchState h oracle params Q B b X k ∘
          measurablePastSampleHistory run k =ᵐ[ℙ]
        localizedPreBatchState run X k := by
    filter_upwards [measurablePastSampleHistory_ae_eq run k] with omega homega
    rw [Function.comp_apply, homega,
      canonicalLocalizedPreBatchState_apply_samples run X initial_mem h_region k omega]
  have hbatchIdentity :
      id ∘ measurableCurrentSampleBatch run k =ᵐ[ℙ]
        (fun omega i ↦ run.sample k i omega) := by
    filter_upwards [measurableCurrentSampleBatch_ae_eq run k] with omega homega
    simpa only [Function.comp_apply, id_eq] using homega
  -- Finally replace both measurable versions by the actual run fields.
  exact hindependent.congr hstateAE hbatchIdentity

/-- Subtracting a constant inside a positive-size
batch average subtracts that constant from the average. -/
private lemma batchAverage_sub
    (batch : ℕ+) (value : ℕ → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) :
    (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, (value i - a) =
      (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, value i - a := by
  -- Pull the constant through the finite average and cancel the positive size.
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
  have hbatch : (batch : ℝ) ≠ 0 := by positivity
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, inv_mul_cancel₀ hbatch, one_smul]

/-- The actual localized state has an almost-everywhere
measurable representative obtained from the finite past sample history. -/
private lemma aemeasurable_localizedPreBatchState
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ) :
    AEMeasurable (localizedPreBatchState run X k) ℙ := by
  -- Feed the almost-everywhere measurable actual history into the canonical
  -- measurable recursion, then use its pointwise specification.
  let past : Ω → Fin k → ℕ → Ξ := fun omega t i ↦ run.sample t i omega
  have hpast : AEMeasurable past ℙ := by
    apply AEMeasurable.of_eval
    intro t
    apply AEMeasurable.of_eval
    intro i
    exact (run.hasLaw_sample t i).aemeasurable
  have hcanonical : AEMeasurable
      (canonicalLocalizedPreBatchState h oracle params Q B b X k ∘ past) ℙ :=
    (measurable_canonicalLocalizedPreBatchState X hX k).comp_aemeasurable hpast
  have hspec :
      canonicalLocalizedPreBatchState h oracle params Q B b X k ∘ past =ᵐ[ℙ]
        localizedPreBatchState run X k := by
    exact Filter.Eventually.of_forall fun omega ↦ by
      simpa only [Function.comp_apply, past] using
        canonicalLocalizedPreBatchState_apply_samples run X initial_mem h_region k omega
  exact hcanonical.congr hspec

/-- The current oracle batch is almost everywhere
measurable as a sample-valued process. -/
private lemma aemeasurable_freshBatch
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    AEMeasurable (fun omega i ↦ run.sample k i omega) ℙ := by
  -- Assemble coordinatewise measurability through the product sigma-algebra.
  exact AEMeasurable.of_eval fun i ↦ (run.hasLaw_sample k i).aemeasurable

/-- The sample coordinates within a fixed fresh batch
are mutually independent. -/
private lemma iIndepFun_freshBatch
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    ProbabilityTheory.iIndepFun (run.sample k) ℙ := by
  -- Restrict global coordinate independence along the injective current-time
  -- embedding.
  have hinjective : Function.Injective (fun i : ℕ ↦ (k, i)) := by
    intro i j hij
    exact congrArg Prod.snd hij
  simpa only using run.independent_sample.precomp hinjective

/-- The survival-masked squared raw SPIDER error at one
iteration. -/
private noncomputable def activeRawGradientErrorIntegrand
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Ω → ℝ :=
  (survivalEvent run X k).indicator (fun omega ↦
    ‖SPIDER.rawEstimate oracle run.point run.sample Q B b k omega -
      gradient f (run.point k omega)‖ ^ 2)

/-- The expected survival-masked squared raw SPIDER
error at one iteration. -/
private noncomputable def activeRawGradientError
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : ℝ :=
  ∫ omega, activeRawGradientErrorIntegrand run X k omega ∂ℙ

/-- The survival-masked squared primal step at one
iteration. -/
private noncomputable def activeStepSquareIntegrand
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Ω → ℝ :=
  (survivalEvent run X k).indicator (fun omega ↦ ‖run.step k omega‖ ^ 2)

/-- Each survival-masked squared step is integrable. -/
private lemma integrable_activeStepSquareIntegrand
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ) :
    Integrable (activeStepSquareIntegrand run X k) ℙ := by
  unfold activeStepSquareIntegrand
  exact (integrableOn_stepSquare_preExit run X hX initial_mem h_region k).integrable_indicator₀
    (nullMeasurableSet_survivalEvent run X hX k)

/-- The expected survival-masked squared step at one
iteration. -/
private noncomputable def activeStepMoment
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : ℝ :=
  ∫ omega, activeStepSquareIntegrand run X k omega ∂ℙ

/-- Every expected survival-masked squared step is
nonnegative. -/
private lemma activeStepMoment_nonneg
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    0 ≤ activeStepMoment run X k := by
  -- The integrand is either zero or a squared norm.
  rw [activeStepMoment]
  exact integral_nonneg fun omega ↦ by
    unfold activeStepSquareIntegrand
    by_cases hsurvival : omega ∈ survivalEvent run X k
    · simp only [Set.indicator_of_mem hsurvival]
      positivity
    · simp only [Set.indicator_of_notMem hsurvival]
      exact le_rfl

/-- At a refresh index, the survival-masked raw SPIDER
error is integrable and bounded by the refresh variance. -/
private lemma activeRawGradientError_refresh
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ) (hrefresh : k % Q = 0) :
    Integrable (activeRawGradientErrorIntegrand run X k) ℙ ∧
      activeRawGradientError run X k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) := by
  classical
  let state := localizedPreBatchState run X k
  let freshBatch : Ω → (ℕ → Ξ) := fun omega i ↦ run.sample k i omega
  have hstate : AEMeasurable state ℙ := by
    simpa only [state] using
      aemeasurable_localizedPreBatchState run X hX initial_mem h_region k
  have hfreshBatch : AEMeasurable freshBatch ℙ := by
    simpa only [freshBatch] using aemeasurable_freshBatch run k
  have hindependent : ProbabilityTheory.IndepFun state freshBatch ℙ := by
    simpa only [state, freshBatch] using
      indepFun_localizedPreBatchState_freshBatch run X hX initial_mem h_region k
  have hbatchIndependent : ProbabilityTheory.iIndepFun (run.sample k) ℙ :=
    iIndepFun_freshBatch run k
  let phi :
      (LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ)) → ℝ := fun z ↦
    if z.1.1 = 1 ∧ z.1.2.1 ∈ h.region then
      ‖(B : ℝ)⁻¹ • ∑ i ∈ Finset.range B,
        (oracle.sampleGradient z.1.2.1 (z.2 i) -
          h.objectiveGradientExtension z.1.2.1)‖ ^ 2
    else 0
  let bound : LocalizedPreBatchState (n := n) (m := m) → ℝ :=
    fun _ ↦ (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ)
  have hphi : Measurable phi := by
    unfold phi
    have hflag : Measurable (fun z :
        LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.1) := by
      fun_prop
    have hpoint : Measurable (fun z :
        LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.1) := by
      fun_prop
    apply Measurable.ite
    · exact ((measurableSet_singleton (1 : ℝ)).preimage hflag).inter
        (h.isOpen_region.measurableSet.preimage hpoint)
    · have hsampled (i : ℕ) : Measurable (fun z :
          LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
            oracle.sampleGradient z.1.2.1 (z.2 i)) :=
        oracle.measurable_sampleGradient.comp
          (hpoint.prodMk ((measurable_pi_apply i).comp measurable_snd))
      have hgradient : Measurable (fun z :
          LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
            h.objectiveGradientExtension z.1.2.1) :=
        h.measurable_objectiveGradientExtension.comp hpoint
      have hsum : Measurable (fun z :
          LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
            ∑ i ∈ Finset.range B,
              (oracle.sampleGradient z.1.2.1 (z.2 i) -
                h.objectiveGradientExtension z.1.2.1)) :=
        Finset.measurable_sum _ fun i _ ↦ (hsampled i).sub hgradient
      exact (hsum.const_smul ((B : ℝ)⁻¹)).norm.pow_const 2
    · exact measurable_const
  have hsection : ∀ s, Integrable (fun d ↦ phi (s, d)) (ℙ.map freshBatch) := by
    intro s
    have hsectionMeasurable : Measurable (fun d ↦ phi (s, d)) :=
      hphi.comp (measurable_const.prodMk measurable_id)
    by_cases hs : s.1 = 1 ∧ s.2.1 ∈ h.region
    · have hfixed := SPIDER.refreshBatchMeanSquare_le
        (oracle := oracle) s.2.1 hs.2 (run.sample k) B
        (run.hasLaw_sample k) hbatchIndependent
      have hgradient := h.objectiveGradientExtension_eq hs.2
      refine (integrable_map_measure hsectionMeasurable.aestronglyMeasurable
        hfreshBatch).2 ?_
      simpa only [Function.comp_def, freshBatch, phi, ite_eq_left hs, hgradient] using hfixed.1
    · have hzero : Integrable (fun _omega : Ω ↦ (0 : ℝ)) ℙ :=
        integrable_const _
      refine (integrable_map_measure hsectionMeasurable.aestronglyMeasurable
        hfreshBatch).2 ?_
      simpa only [Function.comp_def, phi, ite_eq_right hs] using hzero
  have hsectionBound : ∀ s,
      (∫ d, phi (s, d) ∂ℙ.map freshBatch) ≤ bound s := by
    intro s
    have hsectionMeasurable : Measurable (fun d ↦ phi (s, d)) :=
      hphi.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hfreshBatch hsectionMeasurable.aestronglyMeasurable]
    by_cases hs : s.1 = 1 ∧ s.2.1 ∈ h.region
    · have hfixed := SPIDER.refreshBatchMeanSquare_le
        (oracle := oracle) s.2.1 hs.2 (run.sample k) B
        (run.hasLaw_sample k) hbatchIndependent
      have hgradient := h.objectiveGradientExtension_eq hs.2
      simpa only [Function.comp_apply, freshBatch, phi, bound, ite_eq_left hs,
        hgradient] using hfixed.2
    · simp only [phi, bound, ite_eq_right hs, integral_zero]
      positivity
  have hphiNonnegative : ∀ z, 0 ≤ phi z := by
    intro z
    unfold phi
    split
    · positivity
    · exact le_rfl
  have hpair := ProbabilityTheory.IndepFun.integrable_comp_pair_and_integral_le state freshBatch phi bound
    hindependent hstate hfreshBatch hphi.aemeasurable hphiNonnegative
    (Filter.Eventually.of_forall hsection) (integrable_const _)
    (Filter.Eventually.of_forall hsectionBound)
  have hidentify (omega : Ω) :
      phi (state omega, freshBatch omega) =
        activeRawGradientErrorIntegrand run X k omega := by
    by_cases hsurvival : omega ∈ survivalEvent run X k
    · have hsegment :=
        (preExitPrefixBounds run X initial_mem h_region omega k hsurvival).1 k
          (Nat.lt_succ_self k)
      have hx : run.point k omega ∈ h.region :=
        hsegment (left_mem_segment ℝ _ _)
      have hgradient := h.objectiveGradientExtension_eq hx
      simp only [phi, state, freshBatch, localizedPreBatchState,
        Set.indicator_of_mem hsurvival, hx, and_self, ite_eq_left, hgradient,
        activeRawGradientErrorIntegrand]
      rw [SPIDER.rawEstimate_of_refresh oracle run.point run.sample Q B b k omega
          hrefresh,
        batchAverage_sub]
    · simp only [phi, state, freshBatch, localizedPreBatchState,
        Set.indicator_of_notMem hsurvival, activeRawGradientErrorIntegrand]
      simp
  have hintegrable : Integrable (activeRawGradientErrorIntegrand run X k) ℙ :=
    hpair.1.congr (Filter.Eventually.of_forall hidentify)
  refine ⟨hintegrable, ?_⟩
  -- Replace the active raw moment by the independent-pair integral and
  -- integrate the constant variance bound under a probability law.
  rw [activeRawGradientError]
  calc
    (∫ omega, activeRawGradientErrorIntegrand run X k omega ∂ℙ) =
        ∫ omega, phi (state omega, freshBatch omega) ∂ℙ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun omega ↦ (hidentify omega).symm
    _ ≤ ∫ s, bound s ∂ℙ.map state := hpair.2
    _ = (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) := by
      rw [integral_const, Measure.real,
        Measure.map_apply_of_aemeasurable hstate MeasurableSet.univ]
      simp only [Set.preimage_univ, measure_univ,
        ENNReal.toReal_one, one_smul]

/-- At an update index, the survival-masked raw SPIDER
error adds at most one mean-square-Lipschitz innovation to the preceding
masked error. -/
private lemma activeRawGradientError_update
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ) (hupdate : k % Q ≠ 0)
    (hprevious : Integrable
      (activeRawGradientErrorIntegrand run X (k - 1)) ℙ) :
    Integrable (activeRawGradientErrorIntegrand run X k) ℙ ∧
      activeRawGradientError run X k ≤
        activeRawGradientError run X (k - 1) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∫ omega, activeStepSquareIntegrand run X (k - 1) omega ∂ℙ := by
  classical
  have hkPositive : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hkZero
    apply hupdate
    simp only [hkZero, Nat.zero_mod]
  have hkPredSucc : k - 1 + 1 = k := by omega
  have hkPredLt : k - 1 < k + 1 := by omega
  let state := localizedPreBatchState run X k
  let freshBatch : Ω → (ℕ → Ξ) := fun omega i ↦ run.sample k i omega
  have hstate : AEMeasurable state ℙ := by
    simpa only [state] using
      aemeasurable_localizedPreBatchState run X hX initial_mem h_region k
  have hfreshBatch : AEMeasurable freshBatch ℙ := by
    simpa only [freshBatch] using aemeasurable_freshBatch run k
  have hindependent : ProbabilityTheory.IndepFun state freshBatch ℙ := by
    simpa only [state, freshBatch] using
      indepFun_localizedPreBatchState_freshBatch run X hX initial_mem h_region k
  have hbatchIndependent : ProbabilityTheory.iIndepFun (run.sample k) ℙ :=
    iIndepFun_freshBatch run k
  let phi :
      (LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ)) → ℝ := fun z ↦
    if z.1.1 = 1 ∧ z.1.2.1 ∈ h.region ∧ z.1.2.2.1 ∈ h.region then
      ‖(z.1.2.2.2.2 - h.objectiveGradientExtension z.1.2.2.1) +
        (b : ℝ)⁻¹ • ∑ i ∈ Finset.range b,
          ((oracle.sampleGradient z.1.2.1 (z.2 i) -
              oracle.sampleGradient z.1.2.2.1 (z.2 i)) -
            (h.objectiveGradientExtension z.1.2.1 -
              h.objectiveGradientExtension z.1.2.2.1))‖ ^ 2
    else 0
  let bound : LocalizedPreBatchState (n := n) (m := m) → ℝ := fun s ↦
    if s.1 = 1 ∧ s.2.1 ∈ h.region ∧ s.2.2.1 ∈ h.region then
      ‖s.2.2.2.2 - h.objectiveGradientExtension s.2.2.1‖ ^ 2 +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          ‖s.2.1 - s.2.2.1‖ ^ 2
    else 0
  have hflagMeasurable : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.1) := by
    fun_prop
  have hxMeasurable : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.1) := by
    fun_prop
  have hyMeasurable : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦ z.1.2.2.1) := by
    fun_prop
  have hgradientX : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
        h.objectiveGradientExtension z.1.2.1) :=
    h.measurable_objectiveGradientExtension.comp hxMeasurable
  have hgradientY : Measurable (fun z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
        h.objectiveGradientExtension z.1.2.2.1) :=
    h.measurable_objectiveGradientExtension.comp hyMeasurable
  have hconditionMeasurable : MeasurableSet {z :
      LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) |
        z.1.1 = 1 ∧ z.1.2.1 ∈ h.region ∧ z.1.2.2.1 ∈ h.region} := by
    exact (measurableSet_eq_fun hflagMeasurable measurable_const).inter
      ((h.isOpen_region.measurableSet.preimage hxMeasurable).inter
        (h.isOpen_region.measurableSet.preimage hyMeasurable))
  have hphi : Measurable phi := by
    unfold phi
    apply Measurable.ite hconditionMeasurable
    · have hsampledX (i : ℕ) : Measurable (fun z :
          LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
            oracle.sampleGradient z.1.2.1 (z.2 i)) :=
        oracle.measurable_sampleGradient.comp
          (hxMeasurable.prodMk ((measurable_pi_apply i).comp measurable_snd))
      have hsampledY (i : ℕ) : Measurable (fun z :
          LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
            oracle.sampleGradient z.1.2.2.1 (z.2 i)) :=
        oracle.measurable_sampleGradient.comp
          (hyMeasurable.prodMk ((measurable_pi_apply i).comp measurable_snd))
      have hsum : Measurable (fun z :
          LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
            ∑ i ∈ Finset.range b,
              ((oracle.sampleGradient z.1.2.1 (z.2 i) -
                  oracle.sampleGradient z.1.2.2.1 (z.2 i)) -
                (h.objectiveGradientExtension z.1.2.1 -
                  h.objectiveGradientExtension z.1.2.2.1))) :=
        Finset.measurable_sum _ fun i _ ↦
          ((hsampledX i).sub (hsampledY i)).sub (hgradientX.sub hgradientY)
      have hpreviousRaw : Measurable (fun z :
          LocalizedPreBatchState (n := n) (m := m) × (ℕ → Ξ) ↦
            z.1.2.2.2.2) := by
        fun_prop
      exact ((hpreviousRaw.sub hgradientY).add
        (hsum.const_smul ((b : ℝ)⁻¹))).norm.pow_const 2
    · exact measurable_const
  have hboundMeasurable : Measurable bound := by
    unfold bound
    have hflag : Measurable (fun s :
        LocalizedPreBatchState (n := n) (m := m) ↦ s.1) := measurable_fst
    have hxState : Measurable (fun s :
        LocalizedPreBatchState (n := n) (m := m) ↦ s.2.1) := by
      fun_prop
    have hyState : Measurable (fun s :
        LocalizedPreBatchState (n := n) (m := m) ↦ s.2.2.1) := by
      fun_prop
    have hpreviousRaw : Measurable (fun s :
        LocalizedPreBatchState (n := n) (m := m) ↦ s.2.2.2.2) := by
      fun_prop
    have hgradientState : Measurable (fun s :
        LocalizedPreBatchState (n := n) (m := m) ↦
          h.objectiveGradientExtension s.2.2.1) :=
      h.measurable_objectiveGradientExtension.comp hyState
    have hcondition : MeasurableSet {s :
        LocalizedPreBatchState (n := n) (m := m) |
          s.1 = 1 ∧ s.2.1 ∈ h.region ∧ s.2.2.1 ∈ h.region} := by
      exact (measurableSet_eq_fun hflag measurable_const).inter
        ((h.isOpen_region.measurableSet.preimage hxState).inter
          (h.isOpen_region.measurableSet.preimage hyState))
    apply Measurable.ite hcondition
    · exact ((hpreviousRaw.sub hgradientState).norm.pow_const 2).add
        (((hxState.sub hyState).norm.pow_const 2).const_mul
          ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ)))
    · exact measurable_const
  have hsection : ∀ s, Integrable (fun d ↦ phi (s, d)) (ℙ.map freshBatch) := by
    intro s
    have hsectionMeasurable : Measurable (fun d ↦ phi (s, d)) :=
      hphi.comp (measurable_const.prodMk measurable_id)
    by_cases hs : s.1 = 1 ∧ s.2.1 ∈ h.region ∧ s.2.2.1 ∈ h.region
    · have hfixed := SPIDER.updateBatchMeanSquare_le
        (oracle := oracle) s.2.1 hs.2.1 s.2.2.1 hs.2.2
        (s.2.2.2.2 - gradient f s.2.2.1) (run.sample k) b
        (run.hasLaw_sample k) hbatchIndependent
      have hgradientX := h.objectiveGradientExtension_eq hs.2.1
      have hgradientY := h.objectiveGradientExtension_eq hs.2.2
      refine (integrable_map_measure hsectionMeasurable.aestronglyMeasurable
        hfreshBatch).2 ?_
      simpa only [Function.comp_def, freshBatch, phi, ite_eq_left hs,
        hgradientX, hgradientY] using hfixed.1
    · have hzero : Integrable (fun _omega : Ω ↦ (0 : ℝ)) ℙ :=
        integrable_const _
      refine (integrable_map_measure hsectionMeasurable.aestronglyMeasurable
        hfreshBatch).2 ?_
      simpa only [Function.comp_def, phi, ite_eq_right hs] using hzero
  have hsectionBound : ∀ s,
      (∫ d, phi (s, d) ∂ℙ.map freshBatch) ≤ bound s := by
    intro s
    have hsectionMeasurable : Measurable (fun d ↦ phi (s, d)) :=
      hphi.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hfreshBatch hsectionMeasurable.aestronglyMeasurable]
    by_cases hs : s.1 = 1 ∧ s.2.1 ∈ h.region ∧ s.2.2.1 ∈ h.region
    · have hfixed := SPIDER.updateBatchMeanSquare_le
        (oracle := oracle) s.2.1 hs.2.1 s.2.2.1 hs.2.2
        (s.2.2.2.2 - gradient f s.2.2.1) (run.sample k) b
        (run.hasLaw_sample k) hbatchIndependent
      have hgradientX := h.objectiveGradientExtension_eq hs.2.1
      have hgradientY := h.objectiveGradientExtension_eq hs.2.2
      simpa only [Function.comp_apply, freshBatch, phi, bound, ite_eq_left hs,
        hgradientX, hgradientY] using hfixed.2
    · simp only [phi, bound, ite_eq_right hs, integral_zero]
      exact le_rfl
  have hsurvivalCurrent := nullMeasurableSet_survivalEvent run X hX k
  have hsurvivalPrevious :=
    nullMeasurableSet_survivalEvent run X hX (k - 1)
  have hkPredLe : k - 1 ≤ k := by omega
  have hsubset : survivalEvent run X k ⊆ survivalEvent run X (k - 1) :=
    survivalEvent_antitone run X hkPredLe
  let previousSquare : Ω → ℝ := fun omega ↦
    ‖SPIDER.rawEstimate oracle run.point run.sample Q B b (k - 1) omega -
      gradient f (run.point (k - 1) omega)‖ ^ 2
  let stepSquare : Ω → ℝ := fun omega ↦ ‖run.step (k - 1) omega‖ ^ 2
  have hpreviousCurrent : Integrable
      ((survivalEvent run X k).indicator previousSquare) ℙ := by
    have hnested := hprevious.indicator₀ hsurvivalCurrent
    have hmaskEquality :
        (survivalEvent run X k).indicator
            (activeRawGradientErrorIntegrand run X (k - 1)) =
          (survivalEvent run X k).indicator previousSquare := by
      funext omega
      by_cases hcurrent : omega ∈ survivalEvent run X k
      · have hprev : omega ∈ survivalEvent run X (k - 1) := hsubset hcurrent
        simp only [Set.indicator_of_mem hcurrent, activeRawGradientErrorIntegrand,
          Set.indicator_of_mem hprev, previousSquare]
      · simp only [Set.indicator_of_notMem hcurrent]
    rw [hmaskEquality] at hnested
    exact hnested
  have hstepCurrent : Integrable
      ((survivalEvent run X k).indicator stepSquare) ℙ := by
    unfold stepSquare
    exact ((integrableOn_stepSquare_preExit run X hX initial_mem h_region (k - 1)).mono_set
      hsubset).integrable_indicator₀ hsurvivalCurrent
  have hpointSucc (omega : Ω) :
      run.point k omega = run.point (k - 1) omega + run.step (k - 1) omega := by
    simpa only [hkPredSucc] using run.point_succ (k - 1) omega
  have hboundIdentify (omega : Ω) :
      bound (state omega) =
        (survivalEvent run X k).indicator (fun omega' ↦
          previousSquare omega' +
            (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
              stepSquare omega') omega := by
    by_cases hsurvival : omega ∈ survivalEvent run X k
    · have hbounds :=
        preExitPrefixBounds run X initial_mem h_region omega k hsurvival
      have hx : run.point k omega ∈ h.region :=
        hbounds.1 k (Nat.lt_succ_self k) (left_mem_segment ℝ _ _)
      have hy : run.point (k - 1) omega ∈ h.region :=
        hbounds.1 (k - 1) hkPredLt (left_mem_segment ℝ _ _)
      have hgradientY := h.objectiveGradientExtension_eq hy
      simp only [bound, state, localizedPreBatchState,
        Set.indicator_of_mem hsurvival, hx, hy, true_and, ite_true,
        ne_of_gt hkPositive, ite_false, previousSquare, stepSquare,
        hgradientY]
      rw [hpointSucc, add_sub_cancel_left]
    · simp only [bound, state, localizedPreBatchState,
        Set.indicator_of_notMem hsurvival]
      simp
  have hcoefficientNonnegative :
      0 ≤ (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) := by
    positivity
  have hboundComp : Integrable (fun omega ↦ bound (state omega)) ℙ := by
    have hsum := hpreviousCurrent.add
      (hstepCurrent.const_mul
        ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ)))
    have hsumPointwise (omega : Ω) :
          (survivalEvent run X k).indicator previousSquare omega +
            (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
              (survivalEvent run X k).indicator stepSquare omega =
        (survivalEvent run X k).indicator (fun omega' ↦
          previousSquare omega' +
            (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
              stepSquare omega') omega := by
      by_cases hsurvival : omega ∈ survivalEvent run X k
      · simp only [Set.indicator_of_mem hsurvival]
      · simp only [Set.indicator_of_notMem hsurvival, mul_zero, add_zero]
    have hmaskedSum : Integrable (fun omega ↦
        (survivalEvent run X k).indicator (fun omega' ↦
          previousSquare omega' +
            (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
              stepSquare omega') omega) ℙ :=
      hsum.congr (Filter.Eventually.of_forall hsumPointwise)
    exact hmaskedSum.congr (Filter.Eventually.of_forall fun omega ↦
      (hboundIdentify omega).symm)
  have hboundMap : Integrable bound (ℙ.map state) :=
    (integrable_map_measure hboundMeasurable.aestronglyMeasurable hstate).2
      hboundComp
  have hphiNonnegative : ∀ z, 0 ≤ phi z := by
    intro z
    unfold phi
    split
    · positivity
    · exact le_rfl
  have hpair := ProbabilityTheory.IndepFun.integrable_comp_pair_and_integral_le state freshBatch phi bound
    hindependent hstate hfreshBatch hphi.aemeasurable hphiNonnegative
    (Filter.Eventually.of_forall hsection) hboundMap
    (Filter.Eventually.of_forall hsectionBound)
  have hidentify (omega : Ω) :
      phi (state omega, freshBatch omega) =
        activeRawGradientErrorIntegrand run X k omega := by
    by_cases hsurvival : omega ∈ survivalEvent run X k
    · have hbounds :=
        preExitPrefixBounds run X initial_mem h_region omega k hsurvival
      have hx : run.point k omega ∈ h.region :=
        hbounds.1 k (Nat.lt_succ_self k) (left_mem_segment ℝ _ _)
      have hy : run.point (k - 1) omega ∈ h.region :=
        hbounds.1 (k - 1) hkPredLt (left_mem_segment ℝ _ _)
      have hgradientX := h.objectiveGradientExtension_eq hx
      have hgradientY := h.objectiveGradientExtension_eq hy
      have hnonrefreshPred : (k - 1 + 1) % Q ≠ 0 := by
        simpa only [hkPredSucc] using hupdate
      simp only [phi, state, freshBatch, localizedPreBatchState,
        Set.indicator_of_mem hsurvival, hx, hy, and_self, ite_eq_left,
        ne_of_gt hkPositive, ite_false, activeRawGradientErrorIntegrand,
        hgradientX, hgradientY]
      rw [← hkPredSucc,
        SPIDER.rawEstimate_of_update oracle run.point run.sample Q B b (k - 1)
          omega hnonrefreshPred,
        batchAverage_sub]
      simp only [hkPredSucc]
      apply congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      module
    · simp only [phi, state, freshBatch, localizedPreBatchState,
        Set.indicator_of_notMem hsurvival, activeRawGradientErrorIntegrand]
      simp
  have hintegrable : Integrable (activeRawGradientErrorIntegrand run X k) ℙ :=
    hpair.1.congr (Filter.Eventually.of_forall hidentify)
  have hpreviousIntegralLe :
      (∫ omega, (survivalEvent run X k).indicator previousSquare omega ∂ℙ) ≤
        activeRawGradientError run X (k - 1) := by
    have hpointwise (omega : Ω) :
        (survivalEvent run X k).indicator previousSquare omega ≤
          activeRawGradientErrorIntegrand run X (k - 1) omega := by
      by_cases hcurrent : omega ∈ survivalEvent run X k
      · have hprev : omega ∈ survivalEvent run X (k - 1) := hsubset hcurrent
        simp only [Set.indicator_of_mem hcurrent, activeRawGradientErrorIntegrand,
          Set.indicator_of_mem hprev, previousSquare]
        exact le_rfl
      · simp only [Set.indicator_of_notMem hcurrent]
        unfold activeRawGradientErrorIntegrand
        by_cases hprev : omega ∈ survivalEvent run X (k - 1)
        · simp only [Set.indicator_of_mem hprev]
          positivity
        · simp only [Set.indicator_of_notMem hprev]
          exact le_rfl
    rw [activeRawGradientError]
    exact integral_mono hpreviousCurrent hprevious hpointwise
  have hstepPrevious :=
    integrable_activeStepSquareIntegrand run X hX initial_mem h_region (k - 1)
  have hstepCurrentAsActive : Integrable
      ((survivalEvent run X k).indicator stepSquare) ℙ := hstepCurrent
  have hstepIntegralLe :
      (∫ omega, (survivalEvent run X k).indicator stepSquare omega ∂ℙ) ≤
        ∫ omega, activeStepSquareIntegrand run X (k - 1) omega ∂ℙ := by
    have hpointwise (omega : Ω) :
        (survivalEvent run X k).indicator stepSquare omega ≤
          activeStepSquareIntegrand run X (k - 1) omega := by
      by_cases hcurrent : omega ∈ survivalEvent run X k
      · have hprev : omega ∈ survivalEvent run X (k - 1) := hsubset hcurrent
        simp only [Set.indicator_of_mem hcurrent, activeStepSquareIntegrand,
          Set.indicator_of_mem hprev, stepSquare]
        exact le_rfl
      · simp only [Set.indicator_of_notMem hcurrent]
        unfold activeStepSquareIntegrand
        by_cases hprev : omega ∈ survivalEvent run X (k - 1)
        · simp only [Set.indicator_of_mem hprev]
          positivity
        · simp only [Set.indicator_of_notMem hprev]
          exact le_rfl
    exact integral_mono hstepCurrentAsActive hstepPrevious hpointwise
  refine ⟨hintegrable, ?_⟩
  -- Integrate the statewise update bound, then enlarge both current survival
  -- masks to the preceding survival event.
  rw [activeRawGradientError]
  calc
    (∫ omega, activeRawGradientErrorIntegrand run X k omega ∂ℙ) =
        ∫ omega, phi (state omega, freshBatch omega) ∂ℙ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun omega ↦ (hidentify omega).symm
    _ ≤ ∫ s, bound s ∂ℙ.map state := hpair.2
    _ = ∫ omega, bound (state omega) ∂ℙ :=
      integral_map hstate hboundMeasurable.aestronglyMeasurable
    _ = (∫ omega, (survivalEvent run X k).indicator previousSquare omega ∂ℙ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∫ omega, (survivalEvent run X k).indicator stepSquare omega ∂ℙ := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hboundIdentify)]
      have hmaskAddPointwise (omega : Ω) :
          (survivalEvent run X k).indicator (fun omega' ↦
            previousSquare omega' +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                stepSquare omega') omega =
            (survivalEvent run X k).indicator previousSquare omega +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                (survivalEvent run X k).indicator stepSquare omega := by
        by_cases hsurvival : omega ∈ survivalEvent run X k
        · simp only [Set.indicator_of_mem hsurvival]
        · simp only [Set.indicator_of_notMem hsurvival, mul_zero, add_zero]
      rw [integral_congr_ae (Filter.Eventually.of_forall hmaskAddPointwise),
        integral_add hpreviousCurrent
          (hstepCurrent.const_mul
            ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ))),
        integral_const_mul]
    _ ≤ activeRawGradientError run X (k - 1) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∫ omega, activeStepSquareIntegrand run X (k - 1) omega ∂ℙ :=
      add_le_add hpreviousIntegralLe
        (mul_le_mul_of_nonneg_left hstepIntegralLe hcoefficientNonnegative)

/-- Summing prefixes since the latest refresh counts
each nonnegative summand at most the refresh period many times. -/
private lemma sum_lastRefresh_le (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (q K : ℕ) (hq : 0 < q) :
    ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Ico (k - k % q) k, a j ≤
      q * ∑ j ∈ Finset.range K, a j := by
  classical
  -- Put every block prefix over the common horizon before interchanging the
  -- two finite sums.
  have interval_eq_filter (k : ℕ) (hk : k ∈ Finset.range K) :
      Finset.Ico (k - k % q) k =
        (Finset.range K).filter (fun j ↦ j ∈ Finset.Ico (k - k % q) k) := by
    have hk' : k < K := Finset.mem_range.mp hk
    ext j
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  calc
    ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Ico (k - k % q) k, a j =
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range K,
          if j ∈ Finset.Ico (k - k % q) k then a j else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      calc
        ∑ j ∈ Finset.Ico (k - k % q) k, a j =
            ∑ j ∈ (Finset.range K).filter
              (fun j ↦ j ∈ Finset.Ico (k - k % q) k), a j :=
          congrArg (fun s : Finset ℕ ↦ ∑ j ∈ s, a j) (interval_eq_filter k hk)
        _ = ∑ j ∈ Finset.range K,
              if j ∈ Finset.Ico (k - k % q) k then a j else 0 :=
          Finset.sum_filter (fun j ↦ j ∈ Finset.Ico (k - k % q) k) a
    _ = ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          if j ∈ Finset.Ico (k - k % q) k then a j else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ j ∈ Finset.range K, q * a j := by
      apply Finset.sum_le_sum
      intro j hj
      have hsubset :
          (Finset.range K).filter (fun k ↦ j ∈ Finset.Ico (k - k % q) k) ⊆
            Finset.Ioc j (j + q) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
          Finset.mem_Ioc] at hk ⊢
        have hmod : k % q < q := Nat.mod_lt k hq
        omega
      have hcard :
          ((Finset.range K).filter
            (fun k ↦ j ∈ Finset.Ico (k - k % q) k)).card ≤ q := by
        calc
          ((Finset.range K).filter
              (fun k ↦ j ∈ Finset.Ico (k - k % q) k)).card ≤
              (Finset.Ioc j (j + q)).card := Finset.card_le_card hsubset
          _ = q := by simp
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (ha j)
    _ = q * ∑ j ∈ Finset.range K, a j := by
      rw [Finset.mul_sum]

/-- The active raw SPIDER error accumulates update
variance only since its most recent refresh. -/
private lemma activeRawGradientError_le_lastRefresh
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ) :
    Integrable (activeRawGradientErrorIntegrand run X k) ℙ ∧
      activeRawGradientError run X k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ j ∈ Finset.Ico (k - k % Q) k, activeStepMoment run X j := by
  -- Strong induction remains inside the current refresh block and resets the
  -- accumulated variance whenever `k % Q = 0`.
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hrefresh : k % Q = 0
      · have hone := activeRawGradientError_refresh X hX initial_mem run h_region
          k hrefresh
        refine ⟨hone.1, ?_⟩
        simpa only [hrefresh, Nat.sub_zero, Finset.Ico_self, Finset.sum_empty,
          mul_zero, add_zero] using hone.2
      · have hkPositive : 0 < k := by
          exact Nat.pos_of_ne_zero fun hkZero ↦
            hrefresh (by simp only [hkZero, Nat.zero_mod])
        have hkPredSucc : k - 1 + 1 = k := by omega
        have hprevious := ih (k - 1) (by omega)
        have hone := activeRawGradientError_update X hX initial_mem run h_region
          k hrefresh hprevious.1
        refine ⟨hone.1, ?_⟩
        have hQGtOne : 1 < (Q : ℕ) := by
          have hQPositive : 0 < (Q : ℕ) := Q.pos
          by_contra hnot
          have hQeq : (Q : ℕ) = 1 := by omega
          exact hrefresh (by rw [hQeq, Nat.mod_one])
        have hmodSucc :
            k % Q = ((k - 1) % Q + 1) % Q := by
          conv_lhs => rw [← hkPredSucc]
          rw [Nat.add_mod, Nat.mod_eq_of_lt hQGtOne]
        have hpreviousRemainderSucc : (k - 1) % Q + 1 < Q := by
          have hpreviousModLt : (k - 1) % Q < Q :=
            Nat.mod_lt (k - 1) Q.pos
          by_contra hnot
          have heq : (k - 1) % Q + 1 = Q := by omega
          apply hrefresh
          rw [hmodSucc, heq, Nat.mod_self]
        have hkModSucc : k % Q = (k - 1) % Q + 1 := by
          rw [hmodSucc, Nat.mod_eq_of_lt hpreviousRemainderSucc]
        have hblockStart :
            k - k % Q = (k - 1) - (k - 1) % Q := by
          omega
        have hstart_le : k - k % Q ≤ k - 1 := by
          have hkModPositive : 0 < k % Q := Nat.pos_of_ne_zero hrefresh
          omega
        have hblockSum :
            (∑ j ∈ Finset.Ico (k - k % Q) k, activeStepMoment run X j) =
              (∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                activeStepMoment run X j) + activeStepMoment run X (k - 1) := by
          calc
            (∑ j ∈ Finset.Ico (k - k % Q) k, activeStepMoment run X j) =
                ∑ j ∈ Finset.Ico (k - k % Q) ((k - 1) + 1),
                  activeStepMoment run X j := by rw [hkPredSucc]
            _ = (∑ j ∈ Finset.Ico (k - k % Q) (k - 1),
                  activeStepMoment run X j) + activeStepMoment run X (k - 1) :=
              Finset.sum_Ico_succ_top hstart_le (activeStepMoment run X)
            _ = (∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                  activeStepMoment run X j) + activeStepMoment run X (k - 1) := by
              rw [hblockStart]
        have honeBound : activeRawGradientError run X k ≤
            activeRawGradientError run X (k - 1) +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                activeStepMoment run X (k - 1) := by
          simpa only [activeStepMoment] using hone.2
        calc
          activeRawGradientError run X k ≤
              activeRawGradientError run X (k - 1) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  activeStepMoment run X (k - 1) := honeBound
          _ ≤ ((oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                    activeStepMoment run X j) +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                activeStepMoment run X (k - 1) := by
            exact add_le_add hprevious.2 le_rfl
          _ = (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∑ j ∈ Finset.Ico (k - k % Q) k,
                    activeStepMoment run X j := by
            rw [hblockSum]
            ring

/-- Radial clipping cannot increase the active
mean-square gradient error. -/
private lemma activeGradientError_le_activeRawGradientError
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X) (k : ℕ)
    (hraw : Integrable (activeRawGradientErrorIntegrand run X k) ℙ) :
    (∫ omega in survivalEvent run X k, ‖run.gradientError k omega‖ ^ 2 ∂ℙ) ≤
      activeRawGradientError run X k := by
  -- Compare the two indicator integrands pointwise on survival, where the true
  -- gradient lies in the clipping ball supplied by the region condition.
  have hactive := nullMeasurableSet_survivalEvent run X hX k
  have hprojected : Integrable
      ((survivalEvent run X k).indicator
        (fun omega ↦ ‖run.gradientError k omega‖ ^ 2)) ℙ :=
    (integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k).integrable_indicator₀
      hactive
  have hpointwise (omega : Ω) :
      (survivalEvent run X k).indicator
          (fun omega' ↦ ‖run.gradientError k omega'‖ ^ 2) omega ≤
        activeRawGradientErrorIntegrand run X k omega := by
    by_cases hsurvival : omega ∈ survivalEvent run X k
    · have hsegment :=
        (preExitPrefixBounds run X initial_mem h_region omega k hsurvival).1 k
          (Nat.lt_succ_self k)
      have hx : run.point k omega ∈ h.region :=
        hsegment (left_mem_segment ℝ _ _)
      simp only [Set.indicator_of_mem hsurvival,
        activeRawGradientErrorIntegrand]
      rw [run.gradientError_apply, run.gradientEstimate_apply,
        SPIDER.estimate_apply]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (SPIDER.norm_clip_sub_le h.gradientBound _ _
          (h.norm_gradient_le _ hx)) 2
    · simp only [Set.indicator_of_notMem hsurvival,
        activeRawGradientErrorIntegrand]
      exact le_rfl
  -- Integrating the pointwise contraction gives the active raw comparison.
  rw [← integral_indicator₀ hactive, activeRawGradientError]
  exact integral_mono hprojected hraw hpointwise

/-- Summing active step moments recovers the stopped
step energy. -/
private lemma sum_activeStepMoment_eq_stoppedStepEnergy
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) (K : ℕ) :
    ∑ k ∈ Finset.range K, activeStepMoment run X k =
      stoppedStepEnergy run X K := by
  -- Convert each integral of a survival indicator into its set integral.
  rw [stoppedStepEnergy]
  apply Finset.sum_congr rfl
  intro k hk
  rw [activeStepMoment, activeStepSquareIntegrand,
    integral_indicator₀ (nullMeasurableSet_survivalEvent run X hX k)]

/-- The stopped projected-gradient-error energy obeys
the refresh-block SPIDER variance estimate. -/
private lemma stoppedGradientErrorEnergy_le
    (K : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X) :
    stoppedErrorEnergy run X K ≤
      (K : ℝ) * oracle.noiseLevel ^ 2 / (B : ℝ) +
        ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
          stoppedStepEnergy run X K := by
  classical
  -- First combine the last-refresh raw estimate with the clipping contraction
  -- at every active iteration.
  have hrawBound (k : ℕ) (hk : k < K) :
      (∫ omega in survivalEvent run X k, ‖run.gradientError k omega‖ ^ 2 ∂ℙ) ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ j ∈ Finset.Ico (k - k % Q) k, activeStepMoment run X j := by
    have hraw := activeRawGradientError_le_lastRefresh X hX initial_mem run
      h_region k
    exact (activeGradientError_le_activeRawGradientError X hX initial_mem run
      h_region k hraw.1).trans hraw.2
  have hblockCount := sum_lastRefresh_le (activeStepMoment run X)
    (activeStepMoment_nonneg run X) Q K Q.pos
  have hcoefficientNonnegative :
      0 ≤ (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) := by
    positivity
  have hstepSum := sum_activeStepMoment_eq_stoppedStepEnergy run X hX K
  -- Sum the active pointwise bounds, count every update step at most `Q`
  -- times, and identify the resulting active-step sum.
  rw [stoppedErrorEnergy]
  calc
    ∑ k ∈ Finset.range K,
        ∫ omega in survivalEvent run X k, ‖run.gradientError k omega‖ ^ 2 ∂ℙ ≤
        ∑ k ∈ Finset.range K,
          ((oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
            (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
              ∑ j ∈ Finset.Ico (k - k % Q) k,
                activeStepMoment run X j) := by
      exact Finset.sum_le_sum fun k hk ↦ hrawBound k (Finset.mem_range.mp hk)
    _ = (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ k ∈ Finset.range K,
              ∑ j ∈ Finset.Ico (k - k % Q) k,
                activeStepMoment run X j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.mul_sum]
      ring
    _ ≤ (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ((Q : ℕ) * ∑ k ∈ Finset.range K,
              activeStepMoment run X k) := by
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left hblockCount hcoefficientNonnegative) _
    _ = (K : ℝ) * oracle.noiseLevel ^ 2 / (B : ℝ) +
          ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
            stoppedStepEnergy run X K := by
      rw [hstepSum]
      ring

/-- Stopped Lyapunov and SPIDER recursions couple the
total active primal-step and estimator-error energies. -/
private lemma stoppedEnergyCoupling
    (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (h_region : RegionCondition h oracle params confidence X) :
    stoppedStepEnergy run X K ≤
        Base.initialStepBound h params +
          Base.errorStepConstant h params * stoppedErrorEnergy run X K ∧
      stoppedErrorEnergy run X K ≤
        (K : ℝ) * oracle.noiseLevel ^ 2 / (B : ℝ) +
          ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
            stoppedStepEnergy run X K := by
  -- Pair the deterministic active-prefix telescope with the stopped estimator
  -- recursion, keeping the two proof interfaces independent.
  exact ⟨stoppedStepEnergy_le K hK X hX initial_mem run h_region,
    stoppedGradientErrorEnergy_le K X hX initial_mem run h_region⟩

/-- The scheduled inner batch makes the coupled
error-step coefficient at most one half. -/
private lemma scheduledErrorStepCoefficient_le_half (K : ℕ) :
    Base.errorStepConstant h params *
        ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
          (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) ≤
      (1 : ℝ) / 2 := by
  -- Unpack the schedule's sufficient-batch certificate and divide by its size.
  have hbatch := (SPIDER.sufficientInnerBatchSize_iff (Base.errorStepConstant h params)
    oracle.meanSquareLipschitz (SPIDER.refreshPeriod K)
    (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
      oracle.meanSquareLipschitz (SPIDER.refreshPeriod K))).mp
      (SPIDER.roundedInnerBatchSize_isSufficient (Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K))
  have hb : 0 < (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ) := by positivity
  have hdivided :
      (2 * Base.errorStepConstant h params * (SPIDER.refreshPeriod K : ℝ) *
          oracle.meanSquareLipschitz ^ 2) /
          (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ) ≤ 1 := by
    calc
      (2 * Base.errorStepConstant h params * (SPIDER.refreshPeriod K : ℝ) *
          oracle.meanSquareLipschitz ^ 2) /
          (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ) ≤
          (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ) /
            (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ) :=
        (div_le_div_iff_of_pos_right hb).2 hbatch
      _ = 1 := div_self hb.ne'
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  calc
    Base.errorStepConstant h params *
        ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
          (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) =
        ((2 * Base.errorStepConstant h params * (SPIDER.refreshPeriod K : ℝ) *
          oracle.meanSquareLipschitz ^ 2) /
          (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) / 2 := by
      ring
    _ ≤ (1 : ℝ) / 2 := div_le_div_of_nonneg_right hdivided htwoNonneg

/-- The prescribed SPIDER schedule bounds both stopped
estimator-error and stopped primal-step energies by their canonical allowances. -/
theorem scheduledStoppedEnergyBounds
    (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K)
    (h_region : RegionCondition h oracle params confidence X) :
    stoppedErrorEnergy run X K ≤ StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) ∧
      stoppedStepEnergy run X K ≤ StochasticComplexity.stepAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) := by
  -- Absorb the stopped estimator/step coupling using the scheduled half factor.
  have hcoupling := stoppedEnergyCoupling K hK X hX initial_mem run h_region
  have hsteps := hcoupling.1
  have herrors := hcoupling.2
  rw [SPIDER.refreshBatchSize_coe K hK] at herrors
  have hKreal : 0 < (K : ℝ) := by positivity
  have hKzero : (K : ℝ) ≠ 0 := hKreal.ne'
  have hvariance :
      (K : ℝ) * oracle.noiseLevel ^ 2 / K = oracle.noiseLevel ^ 2 := by
    field_simp [hKzero]
  rw [hvariance] at herrors
  have hDpos : 0 < Base.errorStepConstant h params := errorStepConstant_pos
  have hDzero : Base.errorStepConstant h params ≠ 0 := hDpos.ne'
  have hD0pos := initialStepBound_pos X initial_mem h_region
  have hD0nonneg : 0 ≤ Base.initialStepBound h params := hD0pos.le
  have herrorNonneg := stoppedErrorEnergy_nonneg run X K
  have hcoefficientNonneg :
      0 ≤ (SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
        (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ) := by
    positivity
  have hstepsScaled := mul_le_mul_of_nonneg_left hsteps hcoefficientNonneg
  have hcombined :
      stoppedErrorEnergy run X K ≤
        oracle.noiseLevel ^ 2 +
          ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
            (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) *
            (Base.initialStepBound h params +
              Base.errorStepConstant h params * stoppedErrorEnergy run X K) :=
    herrors.trans (add_le_add (le_refl _) hstepsScaled)
  have habsorb := scheduledErrorStepCoefficient_le_half
    (h := h) (oracle := oracle) (params := params) K
  have habsorbCommuted :
      ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
          (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) *
          Base.errorStepConstant h params ≤ (1 : ℝ) / 2 := by
    simpa only [mul_comm] using habsorb
  have habsorbError :=
    mul_le_mul_of_nonneg_right habsorbCommuted herrorNonneg
  have hcoefficientLe :
      (SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
          (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ) ≤
        ((1 : ℝ) / 2) / Base.errorStepConstant h params :=
    (le_div_iff₀ hDpos).2 habsorbCommuted
  have hinitialContribution :=
    mul_le_mul_of_nonneg_right hcoefficientLe hD0nonneg
  have hinitialNormalized :
      ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
          (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) *
          Base.initialStepBound h params ≤
        Base.initialStepBound h params / (2 * Base.errorStepConstant h params) := by
    calc
      ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
          (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) *
          Base.initialStepBound h params ≤
          ((1 : ℝ) / 2) / Base.errorStepConstant h params *
            Base.initialStepBound h params := hinitialContribution
      _ = Base.initialStepBound h params / (2 * Base.errorStepConstant h params) := by
        field_simp [hDzero]
  have hbound :
      stoppedErrorEnergy run X K ≤
        oracle.noiseLevel ^ 2 +
          Base.initialStepBound h params / (2 * Base.errorStepConstant h params) +
          (1 / 2 : ℝ) * stoppedErrorEnergy run X K := by
    calc
      stoppedErrorEnergy run X K ≤
          oracle.noiseLevel ^ 2 +
            ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
              (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) *
              (Base.initialStepBound h params +
                Base.errorStepConstant h params * stoppedErrorEnergy run X K) := hcombined
      _ = oracle.noiseLevel ^ 2 +
          ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
            (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) *
            Base.initialStepBound h params +
          (((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
            (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) *
              Base.errorStepConstant h params) * stoppedErrorEnergy run X K := by
        ring
      _ ≤ oracle.noiseLevel ^ 2 +
          Base.initialStepBound h params / (2 * Base.errorStepConstant h params) +
          (1 / 2 : ℝ) * stoppedErrorEnergy run X K :=
        add_le_add (add_le_add (le_refl _) hinitialNormalized) habsorbError
  have hinitialDouble :
      2 * (Base.initialStepBound h params / (2 * Base.errorStepConstant h params)) =
        Base.initialStepBound h params / Base.errorStepConstant h params := by
    field_simp [hDzero]
  have herrorBound :
      stoppedErrorEnergy run X K ≤ StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) := by
    rw [StochasticComplexity.errorAverageConstant_def]
    linarith [hbound, hinitialDouble]
  have hstepBound :
      stoppedStepEnergy run X K ≤ StochasticComplexity.stepAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) := by
    calc
      stoppedStepEnergy run X K ≤
          Base.initialStepBound h params +
            Base.errorStepConstant h params * stoppedErrorEnergy run X K := hsteps
      _ ≤ Base.initialStepBound h params +
          Base.errorStepConstant h params * StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) :=
        add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left herrorBound hDpos.le)
      _ = StochasticComplexity.stepAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) := by
        rw [StochasticComplexity.errorAverageConstant_def, StochasticComplexity.stepAverageConstant_def]
        field_simp [hDzero]
        ring
  exact ⟨herrorBound, hstepBound⟩

/-- An exit by the horizon has a concrete first-exit
iterate whose objective is controlled by deterministic potential and active errors. -/
private lemma objectiveAtExit_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (hω : exitTime run X ω ≤ K) :
    ∃ j ∈ Set.Icc 1 K, run.point j ω ∉ X ∧
      f (run.point j ω) ≤
        Base.deterministicObjectiveBound h params +
          2 * Base.lyapunovErrorConstant h params * activeErrorEnergyReal run X K ω ∧
      ‖c (run.point j ω)‖ ≤ 2 * params.multiplierBound / params.rho := by
  -- An exit bounded by a natural horizon is finite, so its canonical hitting
  -- index is attained in the complement of the localization set.
  have hexitFinite : exitTime run X ω ≠ ⊤ := by
    intro hexitTop
    simp only [hexitTop, WithTop.top_le_iff] at hω
    exact (WithTop.coe_ne_top : (K : WithTop ℕ) ≠ ⊤) hω
  have hexitPoint :
      run.point (exitTime run X ω).untopA ω ∈ Xᶜ := by
    simpa only [exitTime_def] using
      (MeasureTheory.hittingAfter_mem_set_of_ne_top
        (u := run.point) (s := Xᶜ) (n := 1) (ω := ω) hexitFinite)
  lift exitTime run X ω to ℕ using hexitFinite with j hj
  have hjUpper : j ≤ K := ENat.natCast_le_natCast.mp hω
  have hexitLower : (1 : WithTop ℕ) ≤ exitTime run X ω :=
    MeasureTheory.le_hittingAfter (u := run.point) (s := Xᶜ) (n := 1) ω
  have hjLowerTop : (1 : WithTop ℕ) ≤ (j : WithTop ℕ) :=
    hexitLower.trans_eq hj.symm
  have hjLower : 1 ≤ j := by
    exact_mod_cast hjLowerTop
  have hjOutside : run.point j ω ∉ X := by
    simpa only [WithTop.untopA, WithTop.untopD_coe, Set.mem_compl_iff] using hexitPoint
  -- Truncation does not alter this bounded first-exit index, so the preceding
  -- prefix is precisely a surviving prefix.
  have hKone : 1 ≤ K := by omega
  have hactiveLength : activePrefixLength run X K ω = j := by
    rw [activePrefixLength, ← hj, WithTop.untopD_coe, min_eq_right hjUpper]
  have hjPredLtK : j - 1 < K := by omega
  have hjSurvival : ω ∈ survivalEvent run X (j - 1) := by
    have hspec := (activePrefixLength_spec run X K hKone ω).2.2
      (j - 1) hjPredLtK
    apply hspec.mp
    rw [hactiveLength]
    omega
  have hobjective := objectiveAtPrefixEnd_le_of_survival j hjLower X initial_mem
    run h_region ω hjSurvival
  have hconstraint := constraintNorm_le_of_survival run X initial_mem h_region
    ω j hjLower hjSurvival
  -- The same active-prefix normalization identifies the error sum in that
  -- deterministic bound with the stopped pathwise error energy.
  have hactiveError :
      activeErrorEnergyReal run X K ω =
        ∑ k ∈ Finset.range j, ‖run.gradientError k ω‖ ^ 2 := by
    unfold activeErrorEnergyReal
    rw [activePrefixSum_eq run X K hKone ω
        (fun k ω' ↦ ‖run.gradientError k ω'‖ ^ 2),
      hactiveLength]
  refine ⟨j, ⟨hjLower, hjUpper⟩, hjOutside, ?_, hconstraint⟩
  rw [hactiveError]
  exact hobjective

/-- Exiting by the horizon forces the active error
energy above the confidence-scaled scheduled allowance. -/
private lemma exit_imp_activeErrorEnergy_ge
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (hω : exitTime run X ω ≤ K) :
    ENNReal.ofReal (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence) ≤
      activeErrorEnergy run X K ω := by
  -- Compare the controlled first-exit objective with sublevel containment.
  obtain ⟨j, hj, hjOutside, hobjectiveUpper, hconstraint⟩ :=
    objectiveAtExit_le K hK confidence X initial_mem run h_region ω hω
  have hobjectiveLower :
      objectiveBound h oracle params confidence < f (run.point j ω) := by
    apply lt_of_not_ge
    intro hobjective
    apply hjOutside
    apply h_region.sublevel_subset
    exact (mem_sublevel h oracle params confidence _).2
      ⟨hobjective, hconstraint⟩
  have hcoefficientPos : 0 < Base.lyapunovErrorConstant h params :=
    Base.lyapunovErrorConstant_pos h params
  rw [objectiveBound_def] at hobjectiveLower
  have hnormalizeErrorThreshold :
      2 * Base.lyapunovErrorConstant h params * StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) /
          confidence =
        2 * Base.lyapunovErrorConstant h params *
          (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence) := by
    ring
  rw [hnormalizeErrorThreshold] at hobjectiveLower
  have hactiveLower :
      StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence <
        activeErrorEnergyReal run X K ω := by
    nlinarith
  rw [activeErrorEnergy_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal hactiveLower.le

/-- Under the prescribed SPIDER schedule and buffered localization
conditions with `x₀ ∈ X`, the
probability of leaving `X` by iteration `K` is at most `confidence`. -/
theorem exitProbability_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K)
    (h_region : RegionCondition h oracle params confidence X) :
    ℙ {ω | exitTime run X ω ≤ K} ≤ ENNReal.ofReal confidence := by
  -- A first exit is contained in the Markov event for active error energy.
  have herrorPos : 0 < StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) :=
    errorAverageConstant_pos X initial_mem h_region
  have hthresholdPos :
      0 < StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence :=
    div_pos herrorPos confidence_pos
  have hexitSubset :
      {ω | exitTime run X ω ≤ K} ⊆
        {ω | ENNReal.ofReal (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence) ≤
          activeErrorEnergy run X K ω} := by
    intro ω hω
    exact exit_imp_activeErrorEnergy_ge K hK confidence X
      initial_mem run h_region ω hω
  have hmarkov := measure_activeErrorEnergy_ge_le run X hX initial_mem h_region K
    (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence) hthresholdPos
  have hstopped :=
    (scheduledStoppedEnergyBounds K hK X hX initial_mem run h_region).1
  have hquotient :
      stoppedErrorEnergy run X K /
          (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence) ≤
        StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) /
          (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence) :=
    (div_le_div_iff_of_pos_right hthresholdPos).2 hstopped
  have hcancel :
      StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) /
          (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence) = confidence := by
    field_simp [herrorPos.ne', confidence_pos.ne']
  calc
    ℙ {ω | exitTime run X ω ≤ K} ≤
        ℙ {ω | ENNReal.ofReal
            (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence) ≤
          activeErrorEnergy run X K ω} := measure_mono hexitSubset
    _ ≤ ENNReal.ofReal
        (stoppedErrorEnergy run X K /
          (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence)) := hmarkov
    _ ≤ ENNReal.ofReal
        (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) /
          (StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / confidence)) :=
      ENNReal.ofReal_le_ofReal hquotient
    _ = ENNReal.ofReal confidence := by rw [hcancel]

/-- Under buffered localization with the prescribed SPIDER schedule, the run survives
through iteration `K` with probability at least `1 - confidence`. -/
theorem survivalProbability_ge
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K)
    (h_region : RegionCondition h oracle params confidence X) :
    ENNReal.ofReal (1 - confidence) ≤ ℙ (survivalEvent run X K) := by
  let exitEvent : Set Ω := {ω | exitTime run X ω ≤ K}
  have hexitEvent :
      exitEvent = ⋃ j ∈ Finset.Icc 1 K, run.point j ⁻¹' Xᶜ := by
    ext ω
    simp only [exitEvent, Set.mem_ofPred_eq, exitTime_le_iff]
    simp
  have hexitNullMeasurable : NullMeasurableSet exitEvent ℙ := by
    rw [hexitEvent]
    exact (Finset.Icc 1 K).nullMeasurableSet_biUnion fun j _hj ↦
      (run.aemeasurable_point j).nullMeasurableSet_preimage hX.compl
  have hsurvival : survivalEvent run X K = exitEventᶜ := by
    ext ω
    rw [mem_survivalEvent]
    simp only [Set.mem_compl_iff, exitEvent, Set.mem_ofPred_eq, exitTime_le_iff]
    simp
  have hexit : ℙ exitEvent ≤ ENNReal.ofReal confidence := by
    exact exitProbability_le K hK confidence confidence_pos X hX initial_mem run h_region
  rw [hsurvival, prob_compl_eq_one_sub₀ hexitNullMeasurable,
    ENNReal.ofReal_sub 1 confidence_pos.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hexit 1

/-- Under buffered localization, on survival
through `K` every segment in the length-`K` prefix lies in the regularity region. -/
theorem survival_imp_prefixAdmissible
    (K : ℕ) (confidence : ℝ) (_confidence_pos : 0 < confidence)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (hω : ω ∈ survivalEvent run X K) (k : ℕ) (hk : k < K) :
    segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region := by
  exact preExitSegment run X initial_mem h_region ω k
    (survivalEvent_antitone run X (Nat.le_of_lt hk) hω)

end LALM.StochasticRun.Localization

end
