/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticExit
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.UniformOutput
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.ComparisonConstants
public import ReasLib.Probability.PMF.Uniform
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticResidual
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform stochastic output conditioned on survival

For a SPIDER-scheduled run, the pre-exit energy bounds control the integral of
the squared KKT residual over trajectories that stay in the localization set
through iteration `K`. The output index is drawn independently and uniformly
from `1, …, K - 1`.

The buffered localization condition gives survival probability at least
`1 - confidence`. Dividing the restricted integral by that probability bounds
the conditional mean square by `C_st / ((1 - confidence) * (K - 1))`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

namespace LALM.StochasticRun.UniformOutput

open Localization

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
variable {confidence : ℝ}

/-- The stochastic KKT comparison constant is
nonnegative. -/
private lemma stochasticResidualConstant_nonneg :
    0 ≤ LALM.stochasticResidualConstant h params.delta params.beta params.rho
      params.multiplierBound := by
  -- The second branch of the defining maximum is nonnegative.
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hmultiplierError : 0 ≤ LALM.multiplierErrorConstant h := by
    rw [LALM.multiplierErrorConstant_def]
    positivity
  have hsecond :
      (0 : ℝ) ≤ 2 + LALM.multiplierErrorConstant h / params.rho ^ 2 := by
    positivity
  rw [LALM.stochasticResidualConstant_def]
  exact hsecond.trans (le_max_right _ _)

/-- Adjacent pairs of a nonnegative sequence are
bounded by twice its full prefix sum. -/
private lemma sumAdjacent_le_two_range (a : ℕ → ℝ) (K : ℕ) (hK : 2 ≤ K)
    (ha : ∀ k, 0 ≤ a k) :
    (∑ k ∈ Finset.Icc 1 (K - 1), (a k + a (k - 1))) ≤
      2 * ∑ k ∈ Finset.range K, a k := by
  -- Replace the closed output interval by the half-open prefix interval.
  have hinterval : Finset.Icc 1 (K - 1) = Finset.Ico 1 K := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hshift :
      (∑ k ∈ Finset.Icc 1 (K - 1), a (k - 1)) =
        ∑ k ∈ Finset.range (K - 1), a k := by
    rw [hinterval, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    omega
  -- Both shifted copies are bounded by the same nonnegative prefix sum.
  have hrangeIndex : K - 1 ≤ K := by omega
  have hrange :
      (∑ k ∈ Finset.range (K - 1), a k) ≤ ∑ k ∈ Finset.range K, a k := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hrangeIndex) (fun k _ _ ↦ ha k)
  have honeLeK : 1 ≤ K := by omega
  have hrangeSplit :
      (∑ k ∈ Finset.range K, a k) =
        a 0 + ∑ k ∈ Finset.Icc 1 (K - 1), a k := by
    rw [hinterval, Finset.sum_range_eq_add_Ico a honeLeK]
  rw [Finset.sum_add_distrib, hshift, hrangeSplit]
  linarith [ha 0]

/-- Restricting a product integral with a finite
uniform first coordinate is bounded by the uniform average of its sections. -/
private lemma setLIntegral_uniform_le_sum
    (K : ℕ) (hK : 2 ≤ K) (S : Set Ω) (g : ℕ × Ω → ℝ≥0∞) :
    ∫⁻ output in Set.univ ×ˢ S, g output ∂measure K hK ℙ ≤
      (∑ k ∈ Finset.Icc 1 (K - 1), ∫⁻ ω in S, g (k, ω) ∂ℙ) /
        (Finset.Icc 1 (K - 1)).card := by
  -- Tonelli's inequality reduces the restricted product integral to sections.
  let s := Finset.Icc 1 (K - 1)
  let p := indexLaw K hK
  change (∫⁻ output in Set.univ ×ˢ S, g output ∂p.toMeasure.prod ℙ) ≤ _
  rw [← Measure.prod_restrict]
  calc
    (∫⁻ output, g output ∂
        (p.toMeasure.restrict Set.univ).prod (ℙ.restrict S)) ≤
        ∫⁻ k in Set.univ, ∫⁻ ω in S, g (k, ω) ∂ℙ ∂p.toMeasure :=
      lintegral_prod_le g
    _ = ∑' k, (∫⁻ ω in S, g (k, ω) ∂ℙ) * p.toMeasure {k} := by
      rw [Measure.restrict_univ, lintegral_countable']
    _ = ∑ k ∈ s, (∫⁻ ω in S, g (k, ω) ∂ℙ) * (s.card : ℝ≥0∞)⁻¹ := by
      have hp (k : ℕ) :
          p.toMeasure {k} =
            if k ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
        rw [PMF.toMeasure_apply_singleton p k (MeasurableSet.singleton k)]
        change (PMF.uniformOnFinset s _) k = _
        by_cases hk : k ∈ s
        · simp only [PMF.uniformOnFinset_apply, ite_eq_left hk]
        · simp only [PMF.uniformOnFinset_apply, ite_eq_right hk]
      simp_rw [hp]
      rw [tsum_eq_sum (s := s)]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [ite_eq_left hk]
      · intro k hk
        rw [ite_eq_right hk, mul_zero]
    _ = (∑ k ∈ Finset.Icc 1 (K - 1), ∫⁻ ω in S, g (k, ω) ∂ℙ) /
        (Finset.Icc 1 (K - 1)).card := by
      rw [ENNReal.div_eq_inv_mul, mul_comm, Finset.sum_mul]

/-- On survival through `K`, a fixed residual is
bounded by the adjacent step and estimator-error energies. -/
private lemma residualSq_le_of_survival
    (K : ℕ) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K)
    (h_region : RegionCondition h oracle params confidence X)
    (ω : Ω) (hω : ω ∈ survivalEvent run X K)
    (k : ℕ) (hk_pos : 1 ≤ k) (hk : k < K) :
    KKT.residual f c (run.point (k + 1) ω) (run.multiplier (k + 1) ω) ^ 2 ≤
      LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
          ‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
  -- Extract precisely the current and preceding fixed-path bounds from survival.
  have hbounds := preExitPrefixBounds run X initial_mem h_region ω K hω
  have hsegmentCurrent := hbounds.1 k (by omega)
  have hsegmentPreviousRaw := hbounds.1 (k - 1) (by omega)
  have hpred : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
  have hsegmentPrevious :
      segment ℝ (run.point (k - 1) ω) (run.point k ω) ⊆ h.region := by
    simpa only [hpred] using hsegmentPreviousRaw
  have hstepCurrent := hbounds.2.1 k (by omega)
  have hstepPrevious := hbounds.2.1 (k - 1) (by omega)
  have hmultiplierCurrent := hbounds.2.2 k (by omega)
  have hmultiplierNext := hbounds.2.2 (k + 1) (by omega)
  exact Trajectory.residual_sq_le_of_pathBounds run k hk_pos ω hsegmentCurrent
    hsegmentPrevious hstepCurrent hstepPrevious hmultiplierCurrent
    hmultiplierNext

/-- A surviving fixed-index residual section is
controlled by its four neighboring restricted energy integrals. -/
private lemma survivalRestrictedResidualSection_le
    (K : ℕ) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K)
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ) (hk_pos : 1 ≤ k) (hk : k < K) :
    (∫⁻ ω in survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c (run.point (k + 1) ω)
            (run.multiplier (k + 1) ω) ^ 2) ∂ℙ) ≤
      ENNReal.ofReal
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
          ((∫ ω in survivalEvent run X K, ‖run.step k ω‖ ^ 2 ∂ℙ) +
            (∫ ω in survivalEvent run X K, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
            ((∫ ω in survivalEvent run X K, ‖run.step (k - 1) ω‖ ^ 2 ∂ℙ) +
              ∫ ω in survivalEvent run X K,
                ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ))) := by
  -- Restrict every neighboring moment to the common terminal survival event.
  let C : ℝ := LALM.stochasticResidualConstant h params.delta params.beta params.rho
    params.multiplierBound
  let moments : Ω → ℝ := fun ω ↦
    ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
      ‖run.gradientError k ω‖ ^ 2 + ‖run.gradientError (k - 1) ω‖ ^ 2
  have hkPrev : k - 1 < K := by omega
  have hsurvivalK := nullMeasurableSet_survivalEvent run X hX K
  have hsubsetK : survivalEvent run X K ⊆ survivalEvent run X k :=
    survivalEvent_antitone run X (Nat.le_of_lt hk)
  have hsubsetPrev : survivalEvent run X K ⊆ survivalEvent run X (k - 1) :=
    survivalEvent_antitone run X (Nat.le_of_lt hkPrev)
  have hstepK : IntegrableOn (fun ω ↦ ‖run.step k ω‖ ^ 2)
      (survivalEvent run X K) ℙ :=
    (integrableOn_stepSquare_preExit run X hX initial_mem h_region k).mono_set
      hsubsetK
  have hstepPrev : IntegrableOn (fun ω ↦ ‖run.step (k - 1) ω‖ ^ 2)
      (survivalEvent run X K) ℙ :=
    (integrableOn_stepSquare_preExit run X hX initial_mem h_region (k - 1)).mono_set
      hsubsetPrev
  have herrorK : IntegrableOn (fun ω ↦ ‖run.gradientError k ω‖ ^ 2)
      (survivalEvent run X K) ℙ :=
    (integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k).mono_set
      hsubsetK
  have herrorPrev : IntegrableOn (fun ω ↦ ‖run.gradientError (k - 1) ω‖ ^ 2)
      (survivalEvent run X K) ℙ :=
    (integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region (k - 1)).mono_set
      hsubsetPrev
  have hmoments : IntegrableOn moments (survivalEvent run X K) ℙ :=
    ((hstepK.add hstepPrev).add herrorK).add herrorPrev
  have hC : 0 ≤ C := stochasticResidualConstant_nonneg
  have hright : IntegrableOn (fun ω ↦ C * moments ω)
      (survivalEvent run X K) ℙ := hmoments.const_mul C
  have hmomentsNonneg (ω : Ω) : 0 ≤ moments ω := by
    dsimp only [moments]
    positivity
  have hrightNonneg :
      0 ≤ᵐ[ℙ.restrict (survivalEvent run X K)] fun ω ↦ C * moments ω :=
    ae_of_all _ fun ω ↦ mul_nonneg hC (hmomentsNonneg ω)
  -- Expand the restricted integral only after applying the pathwise comparison.
  have hmomentsIntegral :
      (∫ ω in survivalEvent run X K, moments ω ∂ℙ) =
        (∫ ω in survivalEvent run X K, ‖run.step k ω‖ ^ 2 ∂ℙ) +
          (∫ ω in survivalEvent run X K, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
          ((∫ ω in survivalEvent run X K, ‖run.step (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω in survivalEvent run X K,
              ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ) := by
    have hfirst := integral_add hstepK hstepPrev
    have hsecond := integral_add (hstepK.add hstepPrev) herrorK
    have hthird := integral_add ((hstepK.add hstepPrev).add herrorK) herrorPrev
    have hsecond' :
        (∫ ω in survivalEvent run X K,
          ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
            ‖run.gradientError k ω‖ ^ 2 ∂ℙ) =
          (∫ ω in survivalEvent run X K,
            ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω in survivalEvent run X K,
              ‖run.gradientError k ω‖ ^ 2 ∂ℙ := by
      simpa only [Pi.add_apply] using hsecond
    calc
      (∫ ω in survivalEvent run X K, moments ω ∂ℙ) =
          (∫ ω in survivalEvent run X K,
            ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
              ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
            ∫ ω in survivalEvent run X K,
              ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ := by
        simpa only [moments, Pi.add_apply] using hthird
      _ = ((∫ ω in survivalEvent run X K,
              ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω in survivalEvent run X K,
              ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
            ∫ ω in survivalEvent run X K,
              ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ := by
        rw [hsecond']
      _ = (((∫ ω in survivalEvent run X K, ‖run.step k ω‖ ^ 2 ∂ℙ) +
              ∫ ω in survivalEvent run X K,
                ‖run.step (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω in survivalEvent run X K,
              ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
            ∫ ω in survivalEvent run X K,
              ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ := by
        rw [hfirst]
      _ = (∫ ω in survivalEvent run X K, ‖run.step k ω‖ ^ 2 ∂ℙ) +
          (∫ ω in survivalEvent run X K, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
          ((∫ ω in survivalEvent run X K, ‖run.step (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω in survivalEvent run X K,
              ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ) := by
        ring
  calc
    (∫⁻ ω in survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c (run.point (k + 1) ω)
            (run.multiplier (k + 1) ω) ^ 2) ∂ℙ) ≤
        ∫⁻ ω in survivalEvent run X K, ENNReal.ofReal (C * moments ω) ∂ℙ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem₀ hsurvivalK] with ω hω
      apply ENNReal.ofReal_le_ofReal
      exact residualSq_le_of_survival K confidence X initial_mem run h_region
        ω hω k hk_pos hk
    _ = ENNReal.ofReal
        (∫ ω in survivalEvent run X K, C * moments ω ∂ℙ) :=
      (ofReal_integral_eq_lintegral_ofReal hright hrightNonneg).symm
    _ = ENNReal.ofReal
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
          ((∫ ω in survivalEvent run X K, ‖run.step k ω‖ ^ 2 ∂ℙ) +
            (∫ ω in survivalEvent run X K, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
            ((∫ ω in survivalEvent run X K, ‖run.step (k - 1) ω‖ ^ 2 ∂ℙ) +
              ∫ ω in survivalEvent run X K,
                ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ))) := by
      rw [integral_const_mul, hmomentsIntegral]

/-- The survival-restricted uniform-output residual
numerator is bounded by the canonical complexity constant divided by `K - 1`. -/
private lemma survivalRestrictedResidualLIntegral_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K)
    (h_region : RegionCondition h oracle params confidence X) :
    (∫⁻ output in Set.univ ×ˢ survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c (point run output) (multiplier run output) ^ 2)
          ∂measure K hK ℙ) ≤
      ENNReal.ofReal (StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / ((K : ℝ) - 1)) := by
  -- Use one common terminal survival set for all fixed-index sections.
  let S : Set Ω := survivalEvent run X K
  let C : ℝ := LALM.stochasticResidualConstant h params.delta params.beta params.rho
    params.multiplierBound
  let a : ℕ → ℝ := fun k ↦
    (∫ ω in S, ‖run.step k ω‖ ^ 2 ∂ℙ) +
      ∫ ω in S, ‖run.gradientError k ω‖ ^ 2 ∂ℙ
  have hC : 0 ≤ C := stochasticResidualConstant_nonneg
  have ha (k : ℕ) : 0 ≤ a k := by
    dsimp only [a]
    exact add_nonneg (integral_nonneg fun ω ↦ sq_nonneg _)
      (integral_nonneg fun ω ↦ sq_nonneg _)
  -- Terminally restricted moments are dominated termwise by the stopped energies.
  have hstepRestricted :
      (∑ k ∈ Finset.range K, ∫ ω in S, ‖run.step k ω‖ ^ 2 ∂ℙ) ≤
        stoppedStepEnergy run X K := by
    rw [stoppedStepEnergy]
    apply Finset.sum_le_sum
    intro k hk
    have hklt : k < K := Finset.mem_range.mp hk
    have hsubset : S ⊆ survivalEvent run X k :=
      survivalEvent_antitone run X (Nat.le_of_lt hklt)
    have hintegrable : IntegrableOn (fun ω ↦ ‖run.step k ω‖ ^ 2)
        (survivalEvent run X k) ℙ :=
      integrableOn_stepSquare_preExit run X hX initial_mem h_region k
    exact setIntegral_mono_set hintegrable
      (ae_of_all _ fun ω ↦ sq_nonneg ‖run.step k ω‖)
      (ae_of_all _ hsubset)
  have herrorRestricted :
      (∑ k ∈ Finset.range K,
        ∫ ω in S, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) ≤
        stoppedErrorEnergy run X K := by
    rw [stoppedErrorEnergy]
    apply Finset.sum_le_sum
    intro k hk
    have hklt : k < K := Finset.mem_range.mp hk
    have hsubset : S ⊆ survivalEvent run X k :=
      survivalEvent_antitone run X (Nat.le_of_lt hklt)
    have hintegrable :=
      integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k
    exact setIntegral_mono_set hintegrable
      (ae_of_all _ fun ω ↦ sq_nonneg ‖run.gradientError k ω‖)
      (ae_of_all _ hsubset)
  have htotalRange :
      (∑ k ∈ Finset.range K, a k) ≤
        stoppedStepEnergy run X K + stoppedErrorEnergy run X K := by
    dsimp only [a]
    rw [Finset.sum_add_distrib]
    exact add_le_add hstepRestricted herrorRestricted
  have hstopped := scheduledStoppedEnergyBounds K hK X hX initial_mem run h_region
  have htotalAllowance :
      (∑ k ∈ Finset.range K, a k) ≤
        StochasticComplexity.stepAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) + StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) :=
    htotalRange.trans (add_le_add hstopped.2 hstopped.1)
  have hadjacent := sumAdjacent_le_two_range a K hK ha
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hrealSum :
      (∑ k ∈ Finset.Icc 1 (K - 1), C * (a k + a (k - 1))) ≤
        StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) := by
    calc
      (∑ k ∈ Finset.Icc 1 (K - 1), C * (a k + a (k - 1))) =
          C * ∑ k ∈ Finset.Icc 1 (K - 1), (a k + a (k - 1)) := by
        rw [Finset.mul_sum]
      _ ≤ C * (2 * ∑ k ∈ Finset.range K, a k) :=
        mul_le_mul_of_nonneg_left hadjacent hC
      _ ≤ C * (2 * (StochasticComplexity.stepAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) +
          StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params))) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul_of_nonneg_left htotalAllowance htwoNonneg
      _ = StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) := by
        rw [StochasticComplexity.complexityConstant_def]
        ring
  -- Sum the verified fixed-section estimates and normalize the uniform card.
  have htermNonneg (k : ℕ) (_hk : k ∈ Finset.Icc 1 (K - 1)) :
      0 ≤ C * (a k + a (k - 1)) :=
    mul_nonneg hC (add_nonneg (ha k) (ha (k - 1)))
  have hfixedSum :
      (∑ k ∈ Finset.Icc 1 (K - 1),
        ∫⁻ ω in S,
          ENNReal.ofReal
            (KKT.residual f c (point run (k, ω))
              (multiplier run (k, ω)) ^ 2) ∂ℙ) ≤
        ENNReal.ofReal (StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params)) := by
    calc
      (∑ k ∈ Finset.Icc 1 (K - 1),
        ∫⁻ ω in S,
          ENNReal.ofReal
            (KKT.residual f c (point run (k, ω))
              (multiplier run (k, ω)) ^ 2) ∂ℙ) ≤
          ∑ k ∈ Finset.Icc 1 (K - 1),
            ENNReal.ofReal (C * (a k + a (k - 1))) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkbounds := Finset.mem_Icc.mp hk
        have hklt : k < K := by omega
        simpa only [S, C, a, point_apply, multiplier_apply] using
          survivalRestrictedResidualSection_le K confidence X hX initial_mem run
            h_region k hkbounds.1 hklt
      _ = ENNReal.ofReal
          (∑ k ∈ Finset.Icc 1 (K - 1), C * (a k + a (k - 1))) :=
        (ENNReal.ofReal_sum_of_nonneg htermNonneg).symm
      _ ≤ ENNReal.ofReal (StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params)) :=
        ENNReal.ofReal_le_ofReal hrealSum
  have huniform := setLIntegral_le_uniformAverage (ℙ := ℙ) K hK S
    (fun output ↦ ENNReal.ofReal
      (KKT.residual f c (point run output) (multiplier run output) ^ 2))
  have hcard : (Finset.Icc 1 (K - 1)).card = K - 1 := by
    simp only [Nat.card_Icc]
    omega
  have hKnatOne : 1 < K := by omega
  have hKrealOne : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKnatOne
  have hdenominator : 0 < (K : ℝ) - 1 := by linarith
  have hOneNonneg : (0 : ℝ) ≤ 1 := by norm_num
  calc
    (∫⁻ output in Set.univ ×ˢ survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c (point run output) (multiplier run output) ^ 2)
          ∂measure K hK ℙ) ≤
        (∑ k ∈ Finset.Icc 1 (K - 1),
          ∫⁻ ω in S,
            ENNReal.ofReal
              (KKT.residual f c (point run (k, ω))
                (multiplier run (k, ω)) ^ 2) ∂ℙ) /
          (Finset.Icc 1 (K - 1)).card := by
      simpa only [S] using huniform
    _ ≤ ENNReal.ofReal (StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params)) /
        (Finset.Icc 1 (K - 1)).card :=
      ENNReal.div_le_div_right hfixedSum _
    _ = ENNReal.ofReal
        (StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / ((K : ℝ) - 1)) := by
      rw [hcard, ENNReal.natCast_sub, Nat.cast_one,
        ENNReal.ofReal_div_of_pos hdenominator,
        ENNReal.ofReal_sub (K : ℝ) hOneNonneg,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- Conditioned on survival, the independent uniform output
has squared KKT residual mean at most `C_st / ((1 - confidence) * (K - 1))`. -/
theorem conditionalResidualMeanSquare_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      _root_.LALM.Parameters.positivePenaltyParameters params (Base.errorStepConstant h params) K)
    (h_region : RegionCondition h oracle params confidence X) :
    conditionalResidualMeanSquare run K hK X ≤
      ENNReal.ofReal
        (StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / ((1 - confidence) * ((K : ℝ) - 1))) := by
  -- Bound the restricted numerator and invert the positive survival lower bound.
  have hnumerator := survivalRestrictedResidualLIntegral_le K hK confidence X hX
    initial_mem run h_region
  have hsurvival := survivalProbability_ge K hK confidence confidence_pos X hX
    initial_mem run h_region
  have honeMinusConfidence : 0 < 1 - confidence := sub_pos.mpr confidence_lt_one
  have hprobabilityInv :
      (ℙ (survivalEvent run X K))⁻¹ ≤ (ENNReal.ofReal (1 - confidence))⁻¹ :=
    ENNReal.inv_le_inv.mpr hsurvival
  have hKnatOne : 1 < K := by omega
  have hKrealOne : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKnatOne
  have hKdenominator : 0 < (K : ℝ) - 1 := by linarith
  have hrealQuotient :
      (StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / ((K : ℝ) - 1)) /
          (1 - confidence) =
        StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) /
          ((1 - confidence) * ((K : ℝ) - 1)) := by
    field_simp [honeMinusConfidence.ne', hKdenominator.ne']
  -- The conditional formula is multiplication by the inverse survival mass.
  rw [conditionalResidualMeanSquare_eq_inv_mul_setLIntegral]
  calc
    (ℙ (survivalEvent run X K))⁻¹ *
        (∫⁻ output in Set.univ ×ˢ survivalEvent run X K,
          ENNReal.ofReal
            (KKT.residual f c (point run output) (multiplier run output) ^ 2)
            ∂measure K hK ℙ) ≤
        (ENNReal.ofReal (1 - confidence))⁻¹ *
          (∫⁻ output in Set.univ ×ˢ survivalEvent run X K,
            ENNReal.ofReal
              (KKT.residual f c (point run output) (multiplier run output) ^ 2)
              ∂measure K hK ℙ) :=
      mul_le_mul_of_nonneg_right hprobabilityInv zero_le
    _ ≤ (ENNReal.ofReal (1 - confidence))⁻¹ *
        ENNReal.ofReal
          (StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / ((K : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hnumerator zero_le
    _ = ENNReal.ofReal
        ((StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) / ((K : ℝ) - 1)) /
          (1 - confidence)) := by
      rw [← ENNReal.div_eq_inv_mul,
        ← ENNReal.ofReal_div_of_pos honeMinusConfidence]
    _ = ENNReal.ofReal
        (StochasticComplexity.complexityConstant (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
          (Base.initialStepBound h params) (Base.errorStepConstant h params) /
          ((1 - confidence) * ((K : ℝ) - 1))) := by
      rw [hrealQuotient]

end LALM.StochasticRun.UniformOutput

end
