/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.InverseProblems.ParameterChoice
public import ReasLib.Analysis.InverseProblems.SourceCondition
public import ReasLib.Analysis.InverseProblems.Tikhonov.Benchmark
public import ReasLib.Analysis.InverseProblems.Tikhonov.Objective
public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk.Rates
import ReasLib.Analysis.SpecialFunctions.KernelMomentEvaluation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotics of optimal Tikhonov estimation

An exact spectral power-risk model gives parameter and expected squared
error equivalents in the nonsaturated, critical, and saturated regimes.
The saturated parameter equivalent uses the pointwise squared adjoint
source norm, and the full error equivalents retain the nullspace floor.
-/

public section

noncomputable section

namespace TikhonovEstimation

universe u v w

/-- In an exact power-risk model, adding a nonnegative floor to a nonnegative
risk benchmark gives an equivalent of the objective along eventually positive parameters. -/
lemma PowerRisk.objectiveAlong_isEquivalent_of_risk
    {objective : ℕ → ℝ → ℝ} {floor alphaE benchmark : ℕ → ℝ}
    {b c p q σ : ℝ}
    (h_model : PowerRisk.HasPowerRiskModel
      objective floor b c p q σ)
    (h_alphaE_pos : ∀ᶠ n in Filter.atTop, 0 < alphaE n)
    (h_floor : ∀ n, 0 ≤ floor n)
    (h_nonneg : ∀ n, 0 ≤ benchmark n)
    (h_risk : Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ SeriesRisk.risk (PowerRisk.powerSequence b q) (PowerRisk.powerSequence c p)
        (PowerRisk.noiseLevel σ n) (alphaE n)) benchmark) :
    Asymptotics.IsEquivalent Filter.atTop
      (objectiveAlong objective alphaE)
      (fun n ↦ floor n + benchmark n) := by
  have h := Asymptotics.IsEquivalent.add_add_of_nonneg
    h_floor
    h_nonneg Asymptotics.IsEquivalent.refl h_risk
  apply h.congr_left
  filter_upwards [h_model, h_alphaE_pos] with n hn hpos
  exact (hn (alphaE n) hpos).symm

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable (μ : MeasureTheory.Measure Ω)
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (K : ℕ → H →L[ℝ] F)
variable (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
variable (h_length : ∀ n, (S n).length = ⊤)
variable (fTrue : H) (b c p q σ : ℝ)
variable (η : ℕ → Ω → F)
variable (Rtikh : ℕ → ℝ → F →L[ℝ] H)
variable (alphaE betaE : ℕ → ℝ)

/-- The three parameter equivalents use the nonsaturated benchmark, the
critical root sequence, and the saturated benchmark with the pointwise squared adjoint source norm. -/
@[expose] def OptimalParameterAsymptotics : Prop :=
  (2 * p - q > -1 →
    ParameterChoice.IsAsymptoticallyOptimal alphaE
      (nonsaturatedParameterBenchmark b c p q σ)) ∧
    (2 * p - q = -1 →
      ParameterChoice.IsAsymptoticallyOptimal alphaE betaE) ∧
    (2 * p - q < -1 →
      ParameterChoice.IsAsymptoticallyOptimal alphaE
        (fun n ↦
          saturatedParameterBenchmark c p σ
            (adjointCompSourceNormSq (S n) (h_length n) fTrue) n))

/-- The three expected squared error equivalents add the same nullspace floor
to the nonsaturated, critical, or saturated error benchmark. -/
@[expose] def OptimalExpectedErrorAsymptotics : Prop :=
  (2 * p - q > -1 →
    Asymptotics.IsEquivalent Filter.atTop
      (objectiveAlong (expectedObjective μ K Rtikh fTrue η) alphaE)
      (fun n ↦
        nullspaceErrorFloor K fTrue n +
          nonsaturatedErrorBenchmark b c p q σ n)) ∧
    (2 * p - q = -1 →
      Asymptotics.IsEquivalent Filter.atTop
        (objectiveAlong (expectedObjective μ K Rtikh fTrue η) alphaE)
        (fun n ↦
          nullspaceErrorFloor K fTrue n +
            criticalErrorBenchmark c p σ betaE n)) ∧
    (2 * p - q < -1 →
      Asymptotics.IsEquivalent Filter.atTop
        (objectiveAlong (expectedObjective μ K Rtikh fTrue η) alphaE)
        (fun n ↦
          nullspaceErrorFloor K fTrue n +
            saturatedErrorBenchmark b c p q σ n))

omit [CompleteSpace F] in
/-- In the strict nonsaturated regime of the exact power-risk model, an eventually
positive expected squared error minimizer is equivalent to the normalized noise
variance to the power `p / (p + q)` times the positive constant `parameterConstantC1 b c p q`. -/
theorem optimalParameter_nonsaturated_isOrderOptimalWith
    (h_model : PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ)
    (h_alphaE : ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE)
    (h_alphaE_pos : ∀ᶠ n in Filter.atTop, 0 < alphaE n)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_nonsaturated : -1 < 2 * p - q) :
    ParameterChoice.IsOrderOptimalWith (parameterConstantC1 b c p q) alphaE
      (fun n ↦ ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) := by
  refine (ParameterChoice.IsOrderOptimalWith_iff _ _ _).2
    ⟨parameterConstantC1_pos (b := b) (c := c) (p := p) (q := q)
      h_b h_c h_p h_q h_nonsaturated, ?_⟩
  exact (PowerRisk.parameter_nonsaturated
    h_b h_c h_p h_q h_σ h_model h_alphaE h_alphaE_pos h_nonsaturated).congr_right
      (Filter.Eventually.of_forall (nonsaturatedParameterBenchmark_apply b c p q σ))

omit [CompleteSpace F] in
/-- In the strict saturated regime of the exact power-risk model, an eventually
positive expected squared error minimizer is equivalent to the normalized noise
variance to the power `p / (3 * p + 1)` times a fixed positive constant determined
by the scalar squared source norm. -/
theorem optimalParameter_saturated_isOrderOptimalWith
    (h_model : PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ)
    (h_alphaE : ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE)
    (h_alphaE_pos : ∀ᶠ n in Filter.atTop, 0 < alphaE n)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_saturated : 2 * p - q < -1) :
    ParameterChoice.IsOrderOptimalWith
      (parameterConstantC2 c p (scalarSourceNormSq b c p q)) alphaE
      (fun n ↦ ((σ ^ 2) / (n : ℝ)) ^ (p / (3 * p + 1))) := by
  refine (ParameterChoice.IsOrderOptimalWith_iff _ _ _).2
    ⟨parameterConstantC2_pos (c := c) (p := p) h_c h_p
      (PowerRisk.source_pos h_b h_c h_saturated), ?_⟩
  exact (PowerRisk.parameter_saturated
    h_b h_c h_p h_q h_σ h_model h_alphaE h_alphaE_pos h_saturated).congr_right
      (Filter.Eventually.of_forall
        (saturatedParameterBenchmark_apply c p σ (scalarSourceNormSq b c p q)))

/-- In the saturated regime, an eventually positive minimizing family is
asymptotically equivalent to the benchmark using the pointwise squared adjoint source norm. -/
theorem optimalParameter_saturated
    (h_model : PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ)
    (h_alphaE : ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE)
    (h_alphaE_pos : ∀ᶠ n in Filter.atTop, 0 < alphaE n)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_singular : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourier : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay
      (h_length n) fTrue b q)
    (h_saturated : 2 * p - q < -1) :
    ParameterChoice.IsAsymptoticallyOptimal alphaE
      (fun n ↦ saturatedParameterBenchmark c p σ
        (adjointCompSourceNormSq (S n) (h_length n) fTrue) n) := by
  have h := PowerRisk.parameter_saturated h_b h_c h_p h_q h_σ h_model h_alphaE h_alphaE_pos h_saturated
  apply h.congr_right
  apply Filter.Eventually.of_forall
  intro n
  change saturatedParameterBenchmark c p σ (scalarSourceNormSq b c p q) n =
    saturatedParameterBenchmark c p σ (adjointCompSourceNormSq (S n) (h_length n) fTrue) n
  rw [adjointCompSourceNormSq_eq_of_algebraicDecay
    (S n) (h_length n) fTrue (h_singular n) (h_fourier n)]
  rfl

omit [CompleteSpace F] in
/-- In the nonsaturated regime, the expected squared error along an eventually
positive minimizing family is equivalent to the nullspace floor plus the nonsaturated benchmark. -/
theorem expectedError_nonsaturated
    (h_model : PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ)
    (h_alphaE : ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE)
    (h_alphaE_pos : ∀ᶠ n in Filter.atTop, 0 < alphaE n)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_nonsaturated : -1 < 2 * p - q) :
    Asymptotics.IsEquivalent Filter.atTop
      (objectiveAlong (expectedObjective μ K Rtikh fTrue η) alphaE)
      (fun n ↦ nullspaceErrorFloor K fTrue n + nonsaturatedErrorBenchmark b c p q σ n) := by
  apply PowerRisk.objectiveAlong_isEquivalent_of_risk
    h_model h_alphaE_pos (fun n ↦ sq_nonneg _)
  · intro n
    apply mul_nonneg
    · unfold errorConstantC3
      have hI₂ := KernelMoment.integral_pos (p := p) (j := 2) (s := p)
        (by linarith) (by norm_num; linarith)
      have hI₃ := KernelMoment.integral_pos (p := p) (j := 3) (s := 2 * p)
        (by linarith) (by norm_num; linarith)
      have hB₂ := KernelMoment.integral_pos (p := p) (j := 2) (s := 2 * p - q)
        (by linarith) (by norm_num; linarith)
      have hB₃ := KernelMoment.integral_pos (p := p) (j := 3) (s := 2 * p - q)
        (by linarith) (by norm_num; linarith)
      exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos h_c _).le
        (Real.rpow_nonneg (parameterConstantC1_pos (b := b) (c := c) (p := p) (q := q) h_b h_c h_p h_q h_nonsaturated).le _))
        (add_pos hI₂ (mul_pos hI₃ (div_pos hB₂ hB₃))).le
    · exact Real.rpow_nonneg (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg n)) _
  · exact PowerRisk.risk_nonsaturated h_b h_c h_p h_q h_σ h_model h_alphaE h_alphaE_pos h_nonsaturated

omit [CompleteSpace F] in
/-- In the critical regime, the expected squared error along an eventually
positive minimizing family is equivalent to the nullspace floor plus the benchmark evaluated at
the supplied positive root sequence tending to zero. -/
theorem expectedError_critical
    (h_model : PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ)
    (h_alphaE : ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE)
    (h_alphaE_pos : ∀ᶠ n in Filter.atTop, 0 < alphaE n)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_critical : 2 * p - q = -1)
    (h_betaE : IsCriticalBenchmark b c p σ betaE)
    (h_betaE_pos : ∀ n, 0 < betaE n)
    (h_betaE_tendsto_zero : Filter.Tendsto betaE Filter.atTop (nhds 0))
    : Asymptotics.IsEquivalent Filter.atTop
      (objectiveAlong (expectedObjective μ K Rtikh fTrue η) alphaE)
      (fun n ↦ nullspaceErrorFloor K fTrue n + criticalErrorBenchmark c p σ betaE n) := by
  apply PowerRisk.objectiveAlong_isEquivalent_of_risk
    h_model h_alphaE_pos (fun n ↦ sq_nonneg _)
  · intro n
    have h₂ := PowerRisk.varianceConstant_pos h_c h_p 2 (Or.inl rfl)
    have h₃ := PowerRisk.varianceConstant_pos h_c h_p 3 (Or.inr rfl)
    have hC : 0 < errorConstantC4 c p := by
      simpa only [errorConstantC4, PowerRisk.varianceConstant, Nat.cast_ofNat,
        show ((2 : ℝ) - 1) * p = p by ring,
        show ((3 : ℝ) - 1) * p = 2 * p by ring, mul_add] using add_pos h₂ h₃
    exact mul_nonneg (mul_nonneg hC.le (PowerRisk.noiseLevel_nonneg σ n))
      (Real.rpow_nonneg (h_betaE_pos n).le _)
  · exact PowerRisk.risk_critical h_b h_c h_p h_q h_σ h_model h_alphaE h_alphaE_pos h_critical
      h_betaE h_betaE_pos h_betaE_tendsto_zero

omit [CompleteSpace F] in
/-- In the saturated regime, the expected squared error along an eventually
positive minimizing family is equivalent to the nullspace floor plus the saturated benchmark
built from the scalar squared source norm. -/
theorem expectedError_saturated
    (h_model : PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ)
    (h_alphaE : ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE)
    (h_alphaE_pos : ∀ᶠ n in Filter.atTop, 0 < alphaE n)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_saturated : 2 * p - q < -1) :
    Asymptotics.IsEquivalent Filter.atTop
      (objectiveAlong (expectedObjective μ K Rtikh fTrue η) alphaE)
      (fun n ↦ nullspaceErrorFloor K fTrue n + saturatedErrorBenchmark b c p q σ n) := by
  apply PowerRisk.objectiveAlong_isEquivalent_of_risk
    h_model h_alphaE_pos (fun n ↦ sq_nonneg _)
  · intro n
    apply mul_nonneg
    · unfold errorConstantC5
      have h₂ := PowerRisk.varianceConstant_pos h_c h_p 2 (Or.inl rfl)
      have h₃ := PowerRisk.varianceConstant_pos h_c h_p 3 (Or.inr rfl)
      have hC : 0 < c ^ (1 / p) *
          (KernelMoment.integral p 2 p + KernelMoment.integral p 3 (2 * p)) := by
        simpa only [PowerRisk.varianceConstant, Nat.cast_ofNat,
          show ((2 : ℝ) - 1) * p = p by ring,
          show ((3 : ℝ) - 1) * p = 2 * p by ring, mul_add] using add_pos h₂ h₃
      have hA := PowerRisk.source_pos h_b h_c h_saturated
      have hAp : 0 < parameterConstantC2 c p (scalarSourceNormSq b c p q) := by
        apply parameterConstantC2_pos (c := c) (p := p) h_c h_p
        exact hA
      nlinarith [mul_nonneg hC.le (Real.rpow_pos_of_pos hAp (-(p + 1) / p)).le]
    · exact Real.rpow_nonneg (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg n)) _
  · exact PowerRisk.risk_saturated h_b h_c h_p h_q h_σ h_model h_alphaE h_alphaE_pos h_saturated

/-- In the exact power-law Tikhonov risk model, an eventually positive
minimizing family satisfies the three parameter and three expected squared error equivalents
across the nonsaturated, critical, and saturated regimes. -/
theorem optimalEstimationAsymptotics
    (h_model : PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ)
    (h_alphaE : ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE)
    (h_alphaE_pos : ∀ᶠ n in Filter.atTop, 0 < alphaE n)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_singular : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourier : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay
      (h_length n) fTrue b q)
    (h_betaE : IsCriticalBenchmark b c p σ betaE)
    (h_betaE_pos : ∀ n, 0 < betaE n)
    (h_betaE_tendsto_zero : Filter.Tendsto betaE Filter.atTop (nhds 0)) :
    OptimalParameterAsymptotics K S h_length fTrue b c p q σ alphaE betaE ∧
      OptimalExpectedErrorAsymptotics μ K fTrue b c p q σ η Rtikh alphaE betaE := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · exact fun hs ↦ PowerRisk.parameter_nonsaturated
        h_b h_c h_p h_q h_σ h_model h_alphaE h_alphaE_pos hs
    · exact fun hs ↦ PowerRisk.parameter_critical
        h_b h_c h_p h_q h_σ h_model h_alphaE h_alphaE_pos hs
        h_betaE h_betaE_pos h_betaE_tendsto_zero
    · exact fun hs ↦ optimalParameter_saturated
        μ K S h_length fTrue b c p q σ η Rtikh alphaE
        h_model h_alphaE h_alphaE_pos h_b h_c h_p h_q h_σ h_singular h_fourier hs
  · refine ⟨?_, ?_, ?_⟩
    · exact fun hs ↦ expectedError_nonsaturated
        μ K fTrue b c p q σ η Rtikh alphaE
        h_model h_alphaE h_alphaE_pos h_b h_c h_p h_q h_σ hs
    · exact fun hs ↦ expectedError_critical
        μ K fTrue b c p q σ η Rtikh alphaE betaE
        h_model h_alphaE h_alphaE_pos h_b h_c h_p h_q h_σ hs
        h_betaE h_betaE_pos h_betaE_tendsto_zero
    · exact fun hs ↦ expectedError_saturated
        μ K fTrue b c p q σ η Rtikh alphaE
        h_model h_alphaE h_alphaE_pos h_b h_c h_p h_q h_σ hs

end

end TikhonovEstimation
