/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticLyapunov
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticEstimatorBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal-step and gradient-error mean squares

Summing the Lyapunov descent over an admissible prefix bounds the expected
sum of squared primal steps by an initial allowance `D₀` plus `D₁` times the
expected sum of squared projected-gradient errors. A sufficiently large SPIDER
update batch makes the coupled error coefficient at most one half.

On a prefix of length `K ≥ 2`, the average squared gradient error is at most
`2σ²/B + D₀/(D₁ K)` and the average squared step is at most
`2D₁σ²/B + 2D₀/K`, where `σ` is the oracle noise level and `B` the refresh
batch size. These bounds also hold for almost-surely admissible prefixes.
-/

public section

open MeasureTheory
open scoped InnerProductSpace LALM NNReal

namespace LALM.StochasticRun.Trajectory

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
variable {params : _root_.LALM.Parameters h x₀ multiplier₀} {Q B b : ℕ+}
variable (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
  h oracle ℙ x₀ multiplier₀ params Q B b)

/-- Radial clipping is a measurable map on Euclidean
space. -/
private lemma measurableClip (G : ℝ≥0) :
    Measurable (SPIDER.clip G :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  unfold SPIDER.clip
  apply Measurable.ite
  · exact measurableSet_le continuous_norm.measurable measurable_const
  · exact measurable_id
  · exact (measurable_const.div continuous_norm.measurable).smul measurable_id

/-- Every squared projected-gradient error in an
admissible prefix is integrable. -/
private lemma integrableGradientErrorSquare
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    {K k : ℕ} (h_admissible : run.IsAdmissiblePrefix K) (hk : k < K) :
    Integrable (fun ω ↦ ‖run.gradientError k ω‖ ^ 2) ℙ := by
  have hestimate : AEMeasurable (run.gradientEstimate k) ℙ := by
    have hcomposed := (measurableClip h.gradientBound).comp_aemeasurable
      (run.aemeasurable_rawEstimate k)
    have hestimateEq :
        run.gradientEstimate k =
          SPIDER.clip h.gradientBound ∘
            SPIDER.rawEstimate oracle run.point run.sample Q B b k := by
      funext ω
      rw [run.gradientEstimate_apply, SPIDER.estimate_apply]
      rfl
    rw [hestimateEq]
    exact hcomposed
  have hgradientExtension :
      AEMeasurable (fun ω ↦ h.objectiveGradientExtension (run.point k ω)) ℙ :=
    h.measurable_objectiveGradientExtension.comp_aemeasurable
      (run.aemeasurable_point k)
  have hgradient :
      AEMeasurable (fun ω ↦ gradient f (run.point k ω)) ℙ := by
    apply hgradientExtension.congr
    apply ae_of_all
    intro ω
    have hx :=
      (run.pointsInRegion_iff K).mp h_admissible.pointsInRegion k hk ω
    exact h.objectiveGradientExtension_eq hx
  have herror : AEMeasurable (run.gradientError k) ℙ := by
    have herrorEq :
        run.gradientError k =
          fun ω ↦ run.gradientEstimate k ω - gradient f (run.point k ω) := by
      funext ω
      exact run.gradientError_apply k ω
    rw [herrorEq]
    exact hestimate.sub hgradient
  have hsquareMeasurable :
      AEStronglyMeasurable (fun ω ↦ ‖run.gradientError k ω‖ ^ 2) ℙ :=
    (herror.norm.pow_const 2).aestronglyMeasurable
  have hbound (ω : Ω) :
      ‖(‖run.gradientError k ω‖ ^ 2 : ℝ)‖ ≤
        (2 * (h.gradientBound : ℝ)) ^ 2 := by
    have hx :=
      (run.pointsInRegion_iff K).mp h_admissible.pointsInRegion k hk ω
    have hestimateNorm : ‖run.gradientEstimate k ω‖ ≤ h.gradientBound := by
      rw [run.gradientEstimate_apply, SPIDER.estimate_apply]
      exact SPIDER.norm_clip_le h.gradientBound _
    have hgradientNorm : ‖gradient f (run.point k ω)‖ ≤ h.gradientBound :=
      h.norm_gradient_le _ hx
    have herrorNorm :
        ‖run.gradientError k ω‖ ≤ 2 * (h.gradientBound : ℝ) := by
      rw [run.gradientError_apply]
      calc
        ‖run.gradientEstimate k ω - gradient f (run.point k ω)‖ ≤
            ‖run.gradientEstimate k ω‖ + ‖gradient f (run.point k ω)‖ :=
          norm_sub_le _ _
        _ ≤ 2 * (h.gradientBound : ℝ) := by linarith
    have hclipBoundNonneg : 0 ≤ 2 * (h.gradientBound : ℝ) := by positivity
    have hsquare :=
      (sq_le_sq₀ (norm_nonneg _) hclipBoundNonneg).2 herrorNorm
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsquare
  exact Integrable.mono' (integrable_const _)
    hsquareMeasurable (ae_of_all ℙ hbound)

/-- On an admissible prefix of length at least
two, accumulated step mean square is bounded by the initial allowance and
accumulated error. -/
theorem sum_stepMeanSquare_le_of_isAdmissiblePrefix
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAdmissiblePrefix K) :
    ∑ k ∈ Finset.range K, run.stepMeanSquare k ≤
      Base.initialStepBound h params + Base.errorStepConstant h params *
        ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by
  have hstepIntegrable :
      Integrable (fun ω ↦ ∑ k ∈ Finset.range K, ‖run.step k ω‖ ^ 2) ℙ :=
    integrable_finsetSum (Finset.range K)
      (fun k hk ↦ integrable_step_sq run h_admissible (Finset.mem_range.mp hk))
  have herrorIntegrable (k : ℕ) (hk : k ∈ Finset.range K) :
      Integrable (fun ω ↦ ‖run.gradientError k ω‖ ^ 2) ℙ :=
    integrableGradientErrorSquare run h_admissible (Finset.mem_range.mp hk)
  have herrorsIntegrable :
      Integrable (fun ω ↦
        ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2) ℙ :=
    integrable_finsetSum (Finset.range K) herrorIntegrable
  have hrightIntegrable :
      Integrable (fun ω ↦ Base.initialStepBound h params +
        Base.errorStepConstant h params *
          ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2) ℙ :=
    (integrable_const _).add
      (herrorsIntegrable.const_mul (Base.errorStepConstant h params))
  have hintegral := integral_mono hstepIntegrable hrightIntegrable
    (sum_step_sq_le run K hK h_admissible)
  have hstepIntegral :
      (∫ ω, ∑ k ∈ Finset.range K, ‖run.step k ω‖ ^ 2 ∂ℙ) =
        ∑ k ∈ Finset.range K, run.stepMeanSquare k := by
    rw [integral_finsetSum (Finset.range K)
      (fun k hk ↦ integrable_step_sq run h_admissible (Finset.mem_range.mp hk))]
    rfl
  have herrorIntegral :
      (∫ ω, ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) =
        ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by
    rw [integral_finsetSum (Finset.range K) herrorIntegrable]
    rfl
  have hrightIntegral :
      (∫ ω, Base.initialStepBound h params + Base.errorStepConstant h params *
          ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) =
        Base.initialStepBound h params + Base.errorStepConstant h params *
          ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by
    rw [integral_add (integrable_const _)
      (herrorsIntegrable.const_mul (Base.errorStepConstant h params)),
      integral_const, integral_const_mul, herrorIntegral]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hstepIntegral, hrightIntegral] at hintegral
  exact hintegral

/-- Every projected-gradient-error mean square is
nonnegative. -/
private lemma gradientErrorMeanSquare_nonneg
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    0 ≤ run.gradientErrorMeanSquare k := by
  rw [run.gradientErrorMeanSquare_def]
  exact integral_nonneg fun ω ↦ sq_nonneg ‖run.gradientError k ω‖

/-- The coefficient transferring gradient error to
primal steps is strictly positive. -/
private lemma errorStepConstant_pos
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀) :
    0 < Base.errorStepConstant h params := by
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hfirst : 0 < (2 : ℝ) / params.beta := by positivity
  have hsecond :
      0 ≤ ((4 : ℝ) / h.licqModulus ^ 2) / params.rho := by positivity
  have hsum :
      0 < (2 : ℝ) / params.beta +
        ((4 : ℝ) / h.licqModulus ^ 2) / params.rho :=
    add_pos_of_pos_of_nonneg hfirst hsecond
  rw [Base.errorStepConstant_def, Base.lyapunovErrorConstant_def,
    multiplierErrorConstant_def]
  positivity

/-- A sufficient inner batch makes the coupled
SPIDER error-step coefficient at most one half. -/
private lemma errorStepBatchCoefficient_le_half
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : _root_.LALM.Parameters h x₀ multiplier₀) (Q b : ℕ+)
    (h_batch : SPIDER.SufficientInnerBatchSize (Base.errorStepConstant h params)
      oracle.meanSquareLipschitz Q b) :
    Base.errorStepConstant h params *
        ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) ≤
      (1 : ℝ) / 2 := by
  have hbatch :=
    (SPIDER.sufficientInnerBatchSize_iff (Base.errorStepConstant h params)
      oracle.meanSquareLipschitz Q b).mp h_batch
  have hb : 0 < (b : ℝ) := by positivity
  have hdivided :
      (2 * Base.errorStepConstant h params * (Q : ℝ) *
          oracle.meanSquareLipschitz ^ 2) / (b : ℝ) ≤ 1 := by
    calc
      (2 * Base.errorStepConstant h params * (Q : ℝ) *
          oracle.meanSquareLipschitz ^ 2) / (b : ℝ) ≤
          (b : ℝ) / (b : ℝ) :=
        (div_le_div_iff_of_pos_right hb).2 hbatch
      _ = 1 := div_self hb.ne'
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  calc
    Base.errorStepConstant h params *
        ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) =
        ((2 * Base.errorStepConstant h params * (Q : ℝ) *
          oracle.meanSquareLipschitz ^ 2) / (b : ℝ)) / 2 := by ring
    _ ≤ (1 : ℝ) / 2 := div_le_div_of_nonneg_right hdivided htwoNonneg

/-- On an admissible prefix of length `K ≥ 2`, a sufficient SPIDER inner batch
bounds the average squared projected-gradient error by `2σ²/B + D₀/(D₁ K)`.
Here `σ` is the oracle noise level, `D₀` is the initial step allowance and
`D₁` is the accumulated gradient-error weight. -/
theorem average_gradientErrorMeanSquare_le_of_isAdmissiblePrefix
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAdmissiblePrefix K)
    (h_batch : SPIDER.SufficientInnerBatchSize (Base.errorStepConstant h params)
      oracle.meanSquareLipschitz Q b) :
    (∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K ≤
      2 * oracle.noiseLevel ^ 2 / B +
        Base.initialStepBound h params / (Base.errorStepConstant h params * K) := by
  have hspider := Trajectory.accumulatedGradientErrorMeanSquare_le run K h_admissible.isAE
    (fun k hk ↦ integrable_step_sq run h_admissible hk)
  have hsteps :=
    run.sum_stepMeanSquare_le_of_isAdmissiblePrefix K hK h_admissible
  have habsorb := errorStepBatchCoefficient_le_half h oracle params Q b h_batch
  have hDpos := errorStepConstant_pos h params
  have hDzero : Base.errorStepConstant h params ≠ 0 := hDpos.ne'
  have hD0nonneg := initialStepBound_nonneg run K hK h_admissible
  have herrorSumNonneg :
      0 ≤ ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k :=
    Finset.sum_nonneg fun k _ ↦ gradientErrorMeanSquare_nonneg run k
  have hstepSumNonneg :
      0 ≤ ∑ k ∈ Finset.range K, run.stepMeanSquare k :=
    Finset.sum_nonneg fun k _ ↦ stepMeanSquare_nonneg run k
  have hcoefficientNonneg :
      0 ≤ (Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ) := by
    positivity
  have hstepsScaled :=
    mul_le_mul_of_nonneg_left hsteps hcoefficientNonneg
  have hspiderCombined :
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        K * oracle.noiseLevel ^ 2 / B +
          ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
            (Base.initialStepBound h params + Base.errorStepConstant h params *
              ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) := by
    exact hspider.trans (add_le_add (le_refl _) hstepsScaled)
  have habsorbCommuted :
      ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
          Base.errorStepConstant h params ≤ (1 : ℝ) / 2 := by
    simpa only [mul_comm] using habsorb
  have habsorbError :=
    mul_le_mul_of_nonneg_right habsorbCommuted herrorSumNonneg
  have hcoefficientLe :
      (Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ) ≤
        ((1 : ℝ) / 2) / Base.errorStepConstant h params :=
    (le_div_iff₀ hDpos).2 habsorbCommuted
  have hinitialContribution :=
    mul_le_mul_of_nonneg_right hcoefficientLe hD0nonneg
  have hspiderExpanded :
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        K * oracle.noiseLevel ^ 2 / B +
          ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
            Base.initialStepBound h params +
          (((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
            Base.errorStepConstant h params) *
              ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by
    calc
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
          K * oracle.noiseLevel ^ 2 / B +
            ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
              (Base.initialStepBound h params + Base.errorStepConstant h params *
                ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) :=
        hspiderCombined
      _ = K * oracle.noiseLevel ^ 2 / B +
          ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
            Base.initialStepBound h params +
          (((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
            Base.errorStepConstant h params) *
              ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by ring
  have hinitialNormalized :
      ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
          Base.initialStepBound h params ≤
        Base.initialStepBound h params / (2 * Base.errorStepConstant h params) := by
    calc
      ((Q : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) *
          Base.initialStepBound h params ≤
          ((1 : ℝ) / 2) / Base.errorStepConstant h params *
            Base.initialStepBound h params := hinitialContribution
      _ = Base.initialStepBound h params /
          (2 * Base.errorStepConstant h params) := by
        field_simp [hDzero]
  have hboundExpanded :
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        K * oracle.noiseLevel ^ 2 / B +
          Base.initialStepBound h params / (2 * Base.errorStepConstant h params) +
          (1 / 2 : ℝ) *
            ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k :=
    hspiderExpanded.trans
      (add_le_add
        (add_le_add (le_refl _) hinitialNormalized) habsorbError)
  have hpretotal :
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        2 * (K * oracle.noiseLevel ^ 2 / B) +
          2 * (Base.initialStepBound h params /
            (2 * Base.errorStepConstant h params)) := by
    linarith
  have htotal :
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        2 * (K * oracle.noiseLevel ^ 2 / B) +
          Base.initialStepBound h params / Base.errorStepConstant h params := by
    calc
      ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
          2 * (K * oracle.noiseLevel ^ 2 / B) +
            2 * (Base.initialStepBound h params /
              (2 * Base.errorStepConstant h params)) := hpretotal
      _ = 2 * (K * oracle.noiseLevel ^ 2 / B) +
          Base.initialStepBound h params / Base.errorStepConstant h params := by
        field_simp [hDzero]
  have hKreal : 0 < (K : ℝ) := by positivity
  apply (div_le_iff₀ hKreal).2
  calc
    ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k ≤
        2 * (K * oracle.noiseLevel ^ 2 / B) +
          Base.initialStepBound h params / Base.errorStepConstant h params := htotal
    _ = (2 * oracle.noiseLevel ^ 2 / B +
        Base.initialStepBound h params / (Base.errorStepConstant h params * K)) * K := by
      field_simp [hDzero]

/-- On an admissible prefix of length `K ≥ 2`, a sufficient SPIDER inner batch
bounds the average squared primal step by `2D₁σ²/B + 2D₀/K`, with oracle noise
level `σ`, initial step allowance `D₀` and accumulated gradient-error weight `D₁`. -/
theorem average_stepMeanSquare_le_of_isAdmissiblePrefix
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAdmissiblePrefix K)
    (h_batch : SPIDER.SufficientInnerBatchSize (Base.errorStepConstant h params)
      oracle.meanSquareLipschitz Q b) :
    (∑ k ∈ Finset.range K, run.stepMeanSquare k) / K ≤
      2 * Base.errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
        2 * Base.initialStepBound h params / K := by
  have hsteps :=
    run.sum_stepMeanSquare_le_of_isAdmissiblePrefix K hK h_admissible
  have herrors :=
    run.average_gradientErrorMeanSquare_le_of_isAdmissiblePrefix K hK
      h_admissible h_batch
  have hDpos := errorStepConstant_pos h params
  have hDzero : Base.errorStepConstant h params ≠ 0 := hDpos.ne'
  have hKreal : 0 < (K : ℝ) := by positivity
  have hKzero : (K : ℝ) ≠ 0 := hKreal.ne'
  have hstepsDivided := (div_le_div_iff_of_pos_right hKreal).2 hsteps
  have hstepsNormalized :
      (∑ k ∈ Finset.range K, run.stepMeanSquare k) / K ≤
        Base.initialStepBound h params / K + Base.errorStepConstant h params *
          ((∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K) := by
    calc
      (∑ k ∈ Finset.range K, run.stepMeanSquare k) / K ≤
          (Base.initialStepBound h params + Base.errorStepConstant h params *
            ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K :=
        hstepsDivided
      _ = Base.initialStepBound h params / K + Base.errorStepConstant h params *
          ((∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K) := by
        ring
  have herrorsScaledRaw :=
    mul_le_mul_of_nonneg_left herrors hDpos.le
  have herrorsScaled :
      Base.errorStepConstant h params *
          ((∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K) ≤
        2 * Base.errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
          Base.initialStepBound h params / K := by
    calc
      Base.errorStepConstant h params *
          ((∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K) ≤
          Base.errorStepConstant h params *
            (2 * oracle.noiseLevel ^ 2 / B +
              Base.initialStepBound h params /
                (Base.errorStepConstant h params * K)) := herrorsScaledRaw
      _ = 2 * Base.errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
          Base.initialStepBound h params / K := by
        field_simp [hDzero, hKzero]
  calc
    (∑ k ∈ Finset.range K, run.stepMeanSquare k) / K ≤
        Base.initialStepBound h params / K + Base.errorStepConstant h params *
          ((∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K) :=
      hstepsNormalized
    _ ≤ Base.initialStepBound h params / K +
        (2 * Base.errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
          Base.initialStepBound h params / K) :=
      add_le_add (le_refl _) herrorsScaled
    _ = 2 * Base.errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
        2 * Base.initialStepBound h params / K := by ring

/-- On an almost-surely admissible prefix of length at least two,
accumulated step mean square is bounded by the initial allowance and accumulated
error. -/
theorem sum_stepMeanSquare_le
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAEAdmissiblePrefix K) :
    ∑ k ∈ Finset.range K, run.stepMeanSquare k ≤
      Base.initialStepBound h params + Base.errorStepConstant h params *
        ∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k := by
  obtain ⟨run', hrun'_admissible, _hpoint, _hmultiplier, hstep, herror⟩ :=
    h_admissible.exists_pathwiseVersion run K
  have hstepMeanSquare (k : ℕ) :
      run'.stepMeanSquare k = run.stepMeanSquare k := by
    rw [run'.stepMeanSquare_def, run.stepMeanSquare_def]
    exact integral_congr_ae ((hstep k).fun_comp fun p ↦ ‖p‖ ^ 2)
  have herrorMeanSquare (k : ℕ) :
      run'.gradientErrorMeanSquare k = run.gradientErrorMeanSquare k := by
    rw [run'.gradientErrorMeanSquare_def, run.gradientErrorMeanSquare_def]
    exact integral_congr_ae ((herror k).fun_comp fun e ↦ ‖e‖ ^ 2)
  have hbound := sum_stepMeanSquare_le_of_isAdmissiblePrefix run' K hK
    hrun'_admissible
  simpa only [hstepMeanSquare, herrorMeanSquare] using hbound

/-- On an almost-surely admissible prefix of length `K ≥ 2`, a sufficient SPIDER
inner batch bounds the average squared projected-gradient error by
`2σ²/B + D₀/(D₁ K)`, with oracle noise level `σ`, initial step allowance
`D₀` and accumulated gradient-error weight `D₁`. -/
theorem average_gradientErrorMeanSquare_le
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAEAdmissiblePrefix K)
    (h_batch : SPIDER.SufficientInnerBatchSize (Base.errorStepConstant h params)
      oracle.meanSquareLipschitz Q b) :
    (∑ k ∈ Finset.range K, run.gradientErrorMeanSquare k) / K ≤
      2 * oracle.noiseLevel ^ 2 / B +
        Base.initialStepBound h params / (Base.errorStepConstant h params * K) := by
  obtain ⟨run', hrun'_admissible, _hpoint, _hmultiplier, hstep, herror⟩ :=
    h_admissible.exists_pathwiseVersion run K
  have hstepMeanSquare (k : ℕ) :
      run'.stepMeanSquare k = run.stepMeanSquare k := by
    rw [run'.stepMeanSquare_def, run.stepMeanSquare_def]
    exact integral_congr_ae ((hstep k).fun_comp fun p ↦ ‖p‖ ^ 2)
  have herrorMeanSquare (k : ℕ) :
      run'.gradientErrorMeanSquare k = run.gradientErrorMeanSquare k := by
    rw [run'.gradientErrorMeanSquare_def, run.gradientErrorMeanSquare_def]
    exact integral_congr_ae ((herror k).fun_comp fun e ↦ ‖e‖ ^ 2)
  have hbound :=
    average_gradientErrorMeanSquare_le_of_isAdmissiblePrefix run' K hK
      hrun'_admissible h_batch
  simpa only [hstepMeanSquare, herrorMeanSquare] using hbound

/-- On an almost-surely admissible prefix of length `K ≥ 2`, a sufficient SPIDER
inner batch bounds the average squared primal step by `2D₁σ²/B + 2D₀/K`, with
oracle noise level `σ`, initial step allowance `D₀` and error weight `D₁`. -/
theorem average_stepMeanSquare_le
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAEAdmissiblePrefix K)
    (h_batch : SPIDER.SufficientInnerBatchSize (Base.errorStepConstant h params)
      oracle.meanSquareLipschitz Q b) :
    (∑ k ∈ Finset.range K, run.stepMeanSquare k) / K ≤
      2 * Base.errorStepConstant h params * oracle.noiseLevel ^ 2 / B +
        2 * Base.initialStepBound h params / K := by
  obtain ⟨run', hrun'_admissible, _hpoint, _hmultiplier, hstep, herror⟩ :=
    h_admissible.exists_pathwiseVersion run K
  have hstepMeanSquare (k : ℕ) :
      run'.stepMeanSquare k = run.stepMeanSquare k := by
    rw [run'.stepMeanSquare_def, run.stepMeanSquare_def]
    exact integral_congr_ae ((hstep k).fun_comp fun p ↦ ‖p‖ ^ 2)
  have herrorMeanSquare (k : ℕ) :
      run'.gradientErrorMeanSquare k = run.gradientErrorMeanSquare k := by
    rw [run'.gradientErrorMeanSquare_def, run.gradientErrorMeanSquare_def]
    exact integral_congr_ae ((herror k).fun_comp fun e ↦ ‖e‖ ^ 2)
  have hbound := average_stepMeanSquare_le_of_isAdmissiblePrefix run' K hK
    hrun'_admissible h_batch
  simpa only [hstepMeanSquare, herrorMeanSquare] using hbound

end LALM.StochasticRun.Trajectory

end
