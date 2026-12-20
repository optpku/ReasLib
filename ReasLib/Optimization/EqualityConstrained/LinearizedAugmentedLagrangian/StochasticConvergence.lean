/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticSchedule
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticComplexity
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.UniformOutput
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticLyapunov
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.ComparisonConstants
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticMeanSquare
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticResidual
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticLocalization
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the stochastic linearized augmented Lagrangian method

For a SPIDER-scheduled run with an almost surely admissible prefix of length `K ≥ 2`,
an independent uniform choice among iterates `1, …, K - 1` has expected squared KKT
residual bounded by an explicit constant divided by `K - 1`. The proof combines a
fixed-index residual estimate with prefix bounds on primal steps and gradient
estimation errors. This yields a stochastic approximate KKT pair once `K - 1`
exceeds the corresponding constant times the inverse squared tolerance.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LALM.StochasticRun.UniformOutput

open LALM.StochasticComplexity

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

omit [IsProbabilityMeasure ℙ] in
/-- The stochastic residual mean square only depends
on the almost-everywhere classes of its point and multiplier arguments. -/
private lemma residualMeanSquare_congr
    {x x' : Ω → EuclideanSpace ℝ (Fin n)}
    {multiplier multiplier' : Ω → EuclideanSpace ℝ (Fin m)}
    (hx : x =ᵐ[ℙ] x') (hmultiplier : multiplier =ᵐ[ℙ] multiplier') :
    KKT.Stochastic.residualMeanSquare ℙ f c x multiplier =
      KKT.Stochastic.residualMeanSquare ℙ f c x' multiplier' := by
  rw [KKT.Stochastic.residualMeanSquare_def,
    KKT.Stochastic.residualMeanSquare_def]
  exact lintegral_congr_ae
    (hx.comp₂
      (fun point dual ↦ ENNReal.ofReal (KKT.residual f c point dual ^ 2))
      hmultiplier)

/-- Every stochastic gradient-error mean square is
nonnegative. -/
private lemma gradientErrorMeanSquare_nonneg
    (run : Trajectory (coeff := LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    0 ≤ run.gradientErrorMeanSquare k := by
  rw [run.gradientErrorMeanSquare_def]
  exact integral_nonneg fun ω ↦ sq_nonneg ‖run.gradientError k ω‖

/-- Adjacent pairs of a nonnegative sequence are
bounded by twice its full prefix sum. -/
private lemma sumAdjacent_le_two_range (a : ℕ → ℝ) (K : ℕ) (hK : 2 ≤ K)
    (ha : ∀ k, 0 ≤ a k) :
    (∑ k ∈ Finset.Icc 1 (K - 1), (a k + a (k - 1))) ≤
      2 * ∑ k ∈ Finset.range K, a k := by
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
  rw [Finset.sum_add_distrib, hshift]
  rw [hrangeSplit]
  linarith [ha 0]

/-- The stochastic residual comparison constant is
nonnegative for the admissible positive algorithm parameters. -/
private lemma stochasticResidualConstant_nonneg
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀) :
    0 ≤ LALM.stochasticResidualConstant h params.delta params.beta params.rho
      params.multiplierBound := by
  rw [LALM.stochasticResidualConstant_def]
  have hmultiplierError : 0 ≤ LALM.multiplierErrorConstant h := by
    rw [LALM.multiplierErrorConstant_def]
    positivity
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hsecond :
      0 ≤ 2 + LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 := by
    positivity
  exact hsecond.trans (le_max_right _ _)

/-- One fixed-index stochastic residual mean square
is controlled by the neighboring step and gradient-error mean squares. -/
private lemma fixedResidualMeanSquare_le
    (run : Trajectory (coeff := LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    {K k : ℕ} (h_admissible : run.IsAdmissiblePrefix K)
    (hk_pos : 1 ≤ k) (hk : k < K) :
    KKT.Stochastic.residualMeanSquare ℙ f c
        (run.point (k + 1)) (run.multiplier (k + 1)) ≤
      ENNReal.ofReal
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (run.stepMeanSquare k + run.stepMeanSquare (k - 1) +
            run.gradientErrorMeanSquare k + run.gradientErrorMeanSquare (k - 1))) := by
  let C := LALM.stochasticResidualConstant h params.delta params.beta params.rho
    params.multiplierBound
  let moments : Ω → ℝ := fun ω ↦
    ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
      ‖run.gradientError k ω‖ ^ 2 + ‖run.gradientError (k - 1) ω‖ ^ 2
  have hstepK := run.integrable_step_sq h_admissible hk
  have hkPrev : k - 1 < K := by omega
  have hstepPrev := run.integrable_step_sq h_admissible hkPrev
  have hpoints := (run.pointsInRegion_iff K).mp h_admissible.pointsInRegion
  have herror (j : ℕ) (hj : j < K) : Integrable (fun ω ↦ ‖run.gradientError j ω‖ ^ 2) ℙ := by
    simpa only [integrableOn_univ] using
      Localization.integrableOn_gradientError_sq_of_points_mem run Set.univ
        MeasurableSet.univ.nullMeasurableSet j (fun ω _ ↦ hpoints j hj ω)
  have herrorK := herror k hk
  have herrorPrev := herror (k - 1) hkPrev
  have hmoments : Integrable moments ℙ := by
    exact ((hstepK.add hstepPrev).add herrorK).add herrorPrev
  have hright : Integrable (fun ω ↦ C * moments ω) ℙ := hmoments.const_mul C
  have hC : 0 ≤ C := stochasticResidualConstant_nonneg h params
  have hmomentsNonneg (ω : Ω) : 0 ≤ moments ω := by
    dsimp only [moments]
    positivity
  have hrightNonneg : 0 ≤ᵐ[ℙ] fun ω ↦ C * moments ω :=
    ae_of_all ℙ fun ω ↦ mul_nonneg hC (hmomentsNonneg ω)
  have hmomentsIntegral :
      (∫ ω, moments ω ∂ℙ) =
        run.stepMeanSquare k + run.stepMeanSquare (k - 1) +
          run.gradientErrorMeanSquare k + run.gradientErrorMeanSquare (k - 1) := by
    have hfirst := integral_add hstepK hstepPrev
    have hsecond := integral_add (hstepK.add hstepPrev) herrorK
    have hthird :=
      integral_add ((hstepK.add hstepPrev).add herrorK) herrorPrev
    have hsecond' :
        (∫ ω, ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
            ‖run.gradientError k ω‖ ^ 2 ∂ℙ) =
          (∫ ω, ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω, ‖run.gradientError k ω‖ ^ 2 ∂ℙ := by
      simpa only [Pi.add_apply] using hsecond
    calc
      (∫ ω, moments ω ∂ℙ) =
          (∫ ω, ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
              ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
            ∫ ω, ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ := by
        simpa only [moments, Pi.add_apply] using hthird
      _ = ((∫ ω, ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
          ∫ ω, ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ := by
        rw [hsecond']
      _ = (((∫ ω, ‖run.step k ω‖ ^ 2 ∂ℙ) +
              ∫ ω, ‖run.step (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
          ∫ ω, ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ := by
        rw [hfirst]
      _ = run.stepMeanSquare k + run.stepMeanSquare (k - 1) +
          run.gradientErrorMeanSquare k +
            run.gradientErrorMeanSquare (k - 1) := rfl
  rw [KKT.Stochastic.residualMeanSquare_def]
  calc
    (∫⁻ ω, ENNReal.ofReal
        (KKT.residual f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω) ^ 2) ∂ℙ) ≤
        ∫⁻ ω, ENNReal.ofReal (C * moments ω) ∂ℙ := by
      refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      exact run.residual_sq_le_of_isAdmissiblePrefix h_admissible hk_pos hk ω
    _ = ENNReal.ofReal (∫ ω, C * moments ω ∂ℙ) :=
      (ofReal_integral_eq_lintegral_ofReal hright hrightNonneg).symm
    _ = ENNReal.ofReal (C * ∫ ω, moments ω ∂ℙ) := by
      rw [integral_const_mul]
    _ = ENNReal.ofReal
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (run.stepMeanSquare k + run.stepMeanSquare (k - 1) +
            run.gradientErrorMeanSquare k +
              run.gradientErrorMeanSquare (k - 1))) := by
      rw [hmomentsIntegral]

/-- With the prescribed SPIDER schedule and an almost-surely
admissible length-`K` stochastic NR-LALM prefix, the independent uniform output has
expected squared KKT residual at most `C_st / (K - 1)`. -/
theorem residualMeanSquare_le
    (K : ℕ) (hK : 2 ≤ K)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      LALM.Parameters.positivePenaltyParameters params (LALM.Base.errorStepConstant h params) K)
    (h_admissible : run.IsAEAdmissiblePrefix K) :
    residualMeanSquare (coeff := LALM.Parameters.positivePenaltyParameters) run K hK ≤
      ENNReal.ofReal ((StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) /
          ((K : ℝ) - 1)) := by
  let C := StochasticComplexity.complexityConstant
    (LALM.stochasticResidualConstant h params.delta params.beta params.rho
      params.multiplierBound) oracle.noiseLevel
    (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)
  let errorAverage := errorAverageConstant oracle.noiseLevel
    (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)
  let stepAverage := stepAverageConstant oracle.noiseLevel
    (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)
  obtain ⟨run', hrun'Admissible, hpointAE, hmultiplierAE, _, _⟩ :=
    h_admissible.exists_pathwiseVersion run K
  have hrunSupport :=
    hasRegularOutputPoints_of_isAEAdmissiblePrefix
      (coeff := LALM.Parameters.positivePenaltyParameters) run K h_admissible
  have hrun'Support :=
    hasRegularOutputPoints_of_isAEAdmissiblePrefix
      (coeff := LALM.Parameters.positivePenaltyParameters) run' K hrun'Admissible.isAE
  have hbatch := SPIDER.roundedInnerBatchSize_isSufficient (LALM.Base.errorStepConstant h params)
    oracle.meanSquareLipschitz (SPIDER.refreshPeriod K)
  have herrorAverage :=
    run'.average_gradientErrorMeanSquare_le_of_isAdmissiblePrefix K hK
      hrun'Admissible hbatch
  have hstepAverage :=
    run'.average_stepMeanSquare_le_of_isAdmissiblePrefix K hK
      hrun'Admissible hbatch
  rw [SPIDER.refreshBatchSize_coe K hK] at herrorAverage hstepAverage
  have hKreal : 0 < (K : ℝ) := by positivity
  have hKzero : (K : ℝ) ≠ 0 := hKreal.ne'
  have herrorTotalRaw := (div_le_iff₀ hKreal).mp herrorAverage
  have hstepTotalRaw := (div_le_iff₀ hKreal).mp hstepAverage
  have herrorTotal :
      (∑ k ∈ Finset.range K, run'.gradientErrorMeanSquare k) ≤
        errorAverage := by
    calc
      (∑ k ∈ Finset.range K, run'.gradientErrorMeanSquare k) ≤
          (2 * (oracle.noiseLevel : ℝ) ^ 2 / K +
            LALM.Base.initialStepBound h params / (LALM.Base.errorStepConstant h params * K)) * K :=
        herrorTotalRaw
      _ = errorAverage := by
        dsimp only [errorAverage]
        rw [errorAverageConstant_def]
        field_simp [hKzero]
  have hstepTotal :
      (∑ k ∈ Finset.range K, run'.stepMeanSquare k) ≤
        stepAverage := by
    calc
      (∑ k ∈ Finset.range K, run'.stepMeanSquare k) ≤
          (2 * LALM.Base.errorStepConstant h params * (oracle.noiseLevel : ℝ) ^ 2 / K +
            2 * LALM.Base.initialStepBound h params / K) * K := hstepTotalRaw
      _ = stepAverage := by
        dsimp only [stepAverage]
        rw [stepAverageConstant_def]
        field_simp [hKzero]
  let a : ℕ → ℝ := fun k ↦
    run'.stepMeanSquare k + run'.gradientErrorMeanSquare k
  have ha (k : ℕ) : 0 ≤ a k := by
    exact add_nonneg (run'.stepMeanSquare_nonneg k)
      (gradientErrorMeanSquare_nonneg run' k)
  have htotalRange :
      (∑ k ∈ Finset.range K, a k) ≤
        stepAverage + errorAverage := by
    rw [Finset.sum_add_distrib]
    exact add_le_add hstepTotal herrorTotal
  have hadjacent := sumAdjacent_le_two_range a K hK ha
  have hC := stochasticResidualConstant_nonneg h params
  have hrealSum :
      (∑ k ∈ Finset.Icc 1 (K - 1),
        LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (run'.stepMeanSquare k + run'.stepMeanSquare (k - 1) +
            run'.gradientErrorMeanSquare k +
              run'.gradientErrorMeanSquare (k - 1))) ≤
        C := by
    calc
      (∑ k ∈ Finset.Icc 1 (K - 1),
        LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (run'.stepMeanSquare k + run'.stepMeanSquare (k - 1) +
            run'.gradientErrorMeanSquare k +
              run'.gradientErrorMeanSquare (k - 1))) =
          LALM.stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
            ∑ k ∈ Finset.Icc 1 (K - 1), (a k + a (k - 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [a]
        ring
      _ ≤ LALM.stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
            (2 * ∑ k ∈ Finset.range K, a k) :=
        mul_le_mul_of_nonneg_left hadjacent hC
      _ ≤ LALM.stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
            (2 * (stepAverage +
              errorAverage)) := by
        gcongr
      _ = C := by
        dsimp only [C, stepAverage, errorAverage]
        rw [complexityConstant_def]
        ring
  have htermNonneg (k : ℕ) (_hk : k ∈ Finset.Icc 1 (K - 1)) :
      0 ≤ LALM.stochasticResidualConstant h params.delta params.beta params.rho
        params.multiplierBound *
        (run'.stepMeanSquare k + run'.stepMeanSquare (k - 1) +
          run'.gradientErrorMeanSquare k +
            run'.gradientErrorMeanSquare (k - 1)) := by
    apply mul_nonneg hC
    exact add_nonneg
      (add_nonneg
        (add_nonneg (run'.stepMeanSquare_nonneg k)
          (run'.stepMeanSquare_nonneg (k - 1)))
        (gradientErrorMeanSquare_nonneg run' k))
      (gradientErrorMeanSquare_nonneg run' (k - 1))
  have hfixedSum :
      (∑ k ∈ Finset.Icc 1 (K - 1),
        KKT.Stochastic.residualMeanSquare ℙ f c
          (run'.point (k + 1)) (run'.multiplier (k + 1))) ≤
        ENNReal.ofReal (C) := by
    calc
      (∑ k ∈ Finset.Icc 1 (K - 1),
        KKT.Stochastic.residualMeanSquare ℙ f c
          (run'.point (k + 1)) (run'.multiplier (k + 1))) ≤
          ∑ k ∈ Finset.Icc 1 (K - 1), ENNReal.ofReal
            (LALM.stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound *
              (run'.stepMeanSquare k + run'.stepMeanSquare (k - 1) +
                run'.gradientErrorMeanSquare k +
                  run'.gradientErrorMeanSquare (k - 1))) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkbounds := Finset.mem_Icc.mp hk
        have hklt : k < K := by omega
        exact fixedResidualMeanSquare_le run' hrun'Admissible hkbounds.1 hklt
      _ = ENNReal.ofReal
          (∑ k ∈ Finset.Icc 1 (K - 1),
            LALM.stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound *
              (run'.stepMeanSquare k + run'.stepMeanSquare (k - 1) +
                run'.gradientErrorMeanSquare k +
                  run'.gradientErrorMeanSquare (k - 1))) :=
        (ENNReal.ofReal_sum_of_nonneg htermNonneg).symm
      _ ≤ ENNReal.ofReal (C) :=
        ENNReal.ofReal_le_ofReal hrealSum
  have hcard : (Finset.Icc 1 (K - 1)).card = K - 1 := by
    simp only [Nat.card_Icc]
    omega
  have hKnatOne : 1 < K := by omega
  have hKrealOne : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKnatOne
  have hdenominator : 0 < (K : ℝ) - 1 := by
    linarith
  have hOneNonneg : (0 : ℝ) ≤ 1 := by norm_num
  have hrun'Rate :
      residualMeanSquare (coeff := LALM.Parameters.positivePenaltyParameters) run' K hK ≤
        ENNReal.ofReal (C / ((K : ℝ) - 1)) := by
    rw [residualMeanSquare_eq_expect (coeff := LALM.Parameters.positivePenaltyParameters) run' K hK hrun'Support, hcard,
      ENNReal.natCast_sub, Nat.cast_one]
    calc
      (∑ k ∈ Finset.Icc 1 (K - 1),
          KKT.Stochastic.residualMeanSquare ℙ f c
            (run'.point (k + 1)) (run'.multiplier (k + 1))) /
            ((K : ℝ≥0∞) - 1) ≤
          ENNReal.ofReal (C) /
            ((K : ℝ≥0∞) - 1) :=
        ENNReal.div_le_div_right hfixedSum _
      _ = ENNReal.ofReal
          (C / ((K : ℝ) - 1)) := by
        rw [ENNReal.ofReal_div_of_pos hdenominator,
          ENNReal.ofReal_sub (K : ℝ) hOneNonneg,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have houtputEq : residualMeanSquare (coeff := LALM.Parameters.positivePenaltyParameters) run K hK = residualMeanSquare (coeff := LALM.Parameters.positivePenaltyParameters) run' K hK := by
    rw [residualMeanSquare_eq_expect (coeff := LALM.Parameters.positivePenaltyParameters) run K hK hrunSupport,
      residualMeanSquare_eq_expect (coeff := LALM.Parameters.positivePenaltyParameters) run' K hK hrun'Support]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    exact residualMeanSquare_congr (hpointAE (k + 1)).symm
      (hmultiplierAE (k + 1)).symm
  exact houtputEq.trans_le hrun'Rate

/-- For an almost-surely admissible SPIDER-scheduled prefix with `K ≥ 2`
and positive tolerance `ε`, the independent uniform output is a stochastic
`ε`-KKT pair when `C_st * ε⁻² ≤ K - 1`. -/
theorem isApproximatePair_of_iterationBound
    (K : ℕ) (hK : 2 ≤ K)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      LALM.Parameters.positivePenaltyParameters params (LALM.Base.errorStepConstant h params) K)
    (h_admissible : run.IsAEAdmissiblePrefix K)
    (ε : ℝ≥0) (ε_pos : 0 < ε)
    (h_iterations :
      (StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) *
          (ε : ℝ)⁻¹ ^ 2 ≤ (K : ℝ) - 1) :
    KKT.Stochastic.IsApproximatePair (measure K hK ℙ) f c ε
      (point (coeff := LALM.Parameters.positivePenaltyParameters) run)
          (multiplier (coeff := LALM.Parameters.positivePenaltyParameters) run) := by
  let C := StochasticComplexity.complexityConstant
    (LALM.stochasticResidualConstant h params.delta params.beta params.rho
      params.multiplierBound) oracle.noiseLevel
    (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)
  have hεreal : 0 < (ε : ℝ) := by
    exact_mod_cast ε_pos
  have hεzero : (ε : ℝ) ≠ 0 := hεreal.ne'
  have hKnatOne : 1 < K := by omega
  have hKrealOne : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKnatOne
  have hdenominator : 0 < (K : ℝ) - 1 := by
    linarith
  have hrealRate :
      C / ((K : ℝ) - 1) ≤ (ε : ℝ) ^ 2 := by
    apply (div_le_iff₀ hdenominator).2
    calc
      C =
          (C * (ε : ℝ)⁻¹ ^ 2) *
            (ε : ℝ) ^ 2 := by
        field_simp [hεzero]
      _ ≤ ((K : ℝ) - 1) * (ε : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h_iterations (sq_nonneg (ε : ℝ))
      _ = (ε : ℝ) ^ 2 * ((K : ℝ) - 1) := by ring
  have hrate := residualMeanSquare_le K hK run h_admissible
  have hresidual :
      KKT.Stochastic.residualMeanSquare (measure K hK ℙ) f c
          (point (coeff := LALM.Parameters.positivePenaltyParameters) run)
          (multiplier (coeff := LALM.Parameters.positivePenaltyParameters) run) ≤ (ε : ℝ≥0∞) ^ 2 := by
    calc
      KKT.Stochastic.residualMeanSquare (measure K hK ℙ) f c
          (point (coeff := LALM.Parameters.positivePenaltyParameters) run)
          (multiplier (coeff := LALM.Parameters.positivePenaltyParameters) run) =
        residualMeanSquare (coeff := LALM.Parameters.positivePenaltyParameters) run K hK := rfl
      _ ≤ ENNReal.ofReal
          (C / ((K : ℝ) - 1)) := hrate
      _ ≤ ENNReal.ofReal ((ε : ℝ) ^ 2) :=
        ENNReal.ofReal_le_ofReal hrealRate
      _ = (ε : ℝ≥0∞) ^ 2 := by
        rw [ENNReal.ofReal_pow (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]
  have hpointMeasurable :
      AEMeasurable (point (coeff := LALM.Parameters.positivePenaltyParameters) run) (measure K hK ℙ) := by
    change AEMeasurable
      (fun output : ℕ × Ω ↦ run.point (output.1 + 1) output.2)
      ((indexLaw K hK).toMeasure.prod ℙ)
    exact aemeasurable_from_prod_countable_right (indexLaw K hK).toMeasure ℙ
      (fun k ↦ run.point (k + 1))
      (fun k ↦ run.aemeasurable_point (k + 1))
  have hmultiplierMeasurable :
      AEMeasurable
          (multiplier (coeff := LALM.Parameters.positivePenaltyParameters) run) (measure K hK ℙ) := by
    change AEMeasurable
      (fun output : ℕ × Ω ↦ run.multiplier (output.1 + 1) output.2)
      ((indexLaw K hK).toMeasure.prod ℙ)
    exact aemeasurable_from_prod_countable_right (indexLaw K hK).toMeasure ℙ
      (fun k ↦ run.multiplier (k + 1))
      (fun k ↦ run.aemeasurable_multiplier (k + 1))
  exact KKT.Stochastic.IsApproximatePair.of_residualMeanSquare_le
    hpointMeasurable hmultiplierMeasurable hresidual

end LALM.StochasticRun.UniformOutput

end
