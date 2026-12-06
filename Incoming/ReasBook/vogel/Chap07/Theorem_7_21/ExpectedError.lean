/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import ReasLib.Analysis.InverseProblems.EstimationError
public import ReasLib.Analysis.InverseProblems.NoiseAmplification
public import ReasLib.Analysis.InverseProblems.SourceCondition
public import ReasLib.Analysis.InverseProblems.Tikhonov.Benchmark
public import ReasLib.Analysis.InverseProblems.Tikhonov.Objective
public import ReasLib.Analysis.InverseProblems.WeightedSourceSeries
public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Basic

/-!
# Expected squared estimation error for Tikhonov regularization

The objective evaluates the expected squared error of the reconstruction
at a real parameter. Candidate parameters lie in the nonnegative half-line.
The squared nullspace component gives the error floor in equation (7.81).
The parameter benchmarks in equation (7.80) and the error benchmarks in
equation (7.81) cover the nonsaturated, critical, and saturated regimes.
The saturated formulas use the squared spectral source term for the normal
operator, represented by the sum of the fourth-power-weighted coefficients.
Under the power-law model the source term is a scaled series of shifted powers.
-/

namespace TikhonovEstimation

universe u v w

section Objective

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/- vogel | Chap07.Theorem_7_21 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_21.ExpectedError -/
#check (_root_.TikhonovEstimation.expectedObjective :
  (MeasureTheory.Measure Ω) → (ℕ → H →L[ℝ] F) →
    (ℕ → ℝ → F →L[ℝ] H) → H → (ℕ → Ω → F) → ℕ → ℝ → ℝ)

#check (_root_.TikhonovEstimation.IsTikhonovReconstructionFamily :
  (K : ℕ → H →L[ℝ] F) →
    ((n : ℕ) → ContinuousLinearMap.SingularSystem (K n)) → (ℕ → ℝ → F →L[ℝ] H) → Prop)

#check (_root_.TikhonovEstimation.isTikhonovReconstructionFamily_iff :
  ∀ (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (R : ℕ → ℝ → F →L[ℝ] H),
    IsTikhonovReconstructionFamily K S R ↔
      ∀ n α, (S n).HasTikhonovFilterRepresentation α (R n α))

#check (_root_.TikhonovEstimation.expectedObjective_apply :
  ∀ (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) (n : ℕ) (α : ℝ),
    expectedObjective μ K R fTrue η n α =
      FilterRegularization.expectedSqEstimationError μ (R n α) (K n) fTrue (η n))

end Objective

#check (_root_.TikhonovEstimation.admissibleParameters : ℕ → Set ℝ)

#check (_root_.TikhonovEstimation.mem_admissibleParameters :
  ∀ (n : ℕ) (α : ℝ),
    α ∈ admissibleParameters n ↔ 0 ≤ α)

#check (_root_.TikhonovEstimation.objectiveAlong :
  (ℕ → ℝ → ℝ) → (ℕ → ℝ) → ℕ → ℝ)

#check (_root_.TikhonovEstimation.objectiveAlong_apply :
  ∀ (objective : ℕ → ℝ → ℝ) (α : ℕ → ℝ) (n : ℕ),
    objectiveAlong objective α n = objective n (α n))

section SourceTerms

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

#check (_root_.TikhonovEstimation.adjointCompSourceSeries :
  {K : H →L[ℝ] F} →
    (S : ContinuousLinearMap.SingularSystem K) → S.length = ⊤ → H → ℕ+ → ℝ)

#check (_root_.TikhonovEstimation.adjointCompSourceSeries_apply :
  ∀ {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H) (i : ℕ+),
    adjointCompSourceSeries S h_length fTrue i =
      S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 /
        (S.singularValueSequence h_length i ^ 4))

#check (_root_.TikhonovEstimation.adjointCompSourceNormSq :
  {K : H →L[ℝ] F} →
    (S : ContinuousLinearMap.SingularSystem K) → S.length = ⊤ → H → ℝ)

#check (_root_.TikhonovEstimation.adjointCompSourceNormSq_def :
  ∀ {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K)
    (h_length : S.length = ⊤) (fTrue : H),
    adjointCompSourceNormSq S h_length fTrue =
      tsum (adjointCompSourceSeries S h_length fTrue))

#check (_root_.TikhonovEstimation.nullspaceErrorFloor :
  (ℕ → H →L[ℝ] F) → H → ℕ → ℝ)

#check (_root_.TikhonovEstimation.nullspaceErrorFloor_apply :
  ∀ (K : ℕ → H →L[ℝ] F) (fTrue : H) (n : ℕ),
    nullspaceErrorFloor K fTrue n =
      ‖FilterRegularization.nullspaceComponent (K n) fTrue‖ ^ 2)

end SourceTerms

#check (_root_.TikhonovEstimation.parameterConstantC1 :
  ℝ → ℝ → ℝ → ℝ → ℝ)

#check (_root_.TikhonovEstimation.parameterConstantC1_def :
  ∀ (b c p q : ℝ),
    parameterConstantC1 b c p q =
      ((c ^ (q / p) * KernelMoment.integral p 3 (2 * p)) /
          (b * KernelMoment.integral p 3 (2 * p - q))) ^ (p / (p + q)))

#check (_root_.TikhonovEstimation.parameterConstantC2 :
  ℝ → ℝ → ℝ → ℝ)

#check (_root_.TikhonovEstimation.parameterConstantC2_def :
  ∀ (c p kStarKNormSq : ℝ),
    parameterConstantC2 c p kStarKNormSq =
      ((c ^ (1 / p) * KernelMoment.integral p 3 (2 * p)) / kStarKNormSq) ^
        (p / (3 * p + 1)))

#check (_root_.TikhonovEstimation.criticalRootRhs :
  ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

#check (_root_.TikhonovEstimation.errorConstantC3 :
  ℝ → ℝ → ℝ → ℝ → ℝ)

#check (_root_.TikhonovEstimation.errorConstantC4 :
  ℝ → ℝ → ℝ)

#check (_root_.TikhonovEstimation.scalarSourceNormSq :
  ℝ → ℝ → ℝ → ℝ → ℝ)

#check (_root_.TikhonovEstimation.errorConstantC5 :
  ℝ → ℝ → ℝ → ℝ)

#check (_root_.TikhonovEstimation.SatisfiesCriticalRootEquation :
  ℝ → ℝ → ℝ → ℝ → ℕ → ℝ → Prop)

#check (_root_.TikhonovEstimation.IsCriticalBenchmark :
  ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → Prop)

#check (_root_.TikhonovEstimation.isCriticalBenchmark_iff :
  ∀ (b c p σ : ℝ) (βe : ℕ → ℝ),
    IsCriticalBenchmark b c p σ βe ↔
      ∀ᶠ n in Filter.atTop, SatisfiesCriticalRootEquation b c p σ n (βe n))

#check (_root_.TikhonovEstimation.nonsaturatedParameterBenchmark :
  ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

#check (_root_.TikhonovEstimation.saturatedParameterBenchmark :
  ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

#check (_root_.TikhonovEstimation.nonsaturatedErrorBenchmark :
  ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

#check (_root_.TikhonovEstimation.criticalErrorBenchmark :
  ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ)

#check (_root_.TikhonovEstimation.saturatedErrorBenchmark :
  ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

#check (_root_.TikhonovEstimation.nonsaturatedParameterBenchmark_apply :
  ∀ (b c p q σ : ℝ) (n : ℕ),
    nonsaturatedParameterBenchmark b c p q σ n =
      parameterConstantC1 b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))))

#check (_root_.TikhonovEstimation.saturatedParameterBenchmark_apply :
  ∀ (c p σ kStarKNormSq : ℝ) (n : ℕ),
    saturatedParameterBenchmark c p σ kStarKNormSq n =
      parameterConstantC2 c p kStarKNormSq * (((σ ^ 2) / (n : ℝ)) ^ (p / (3 * p + 1))))

#check (_root_.TikhonovEstimation.nonsaturatedErrorBenchmark_apply :
  ∀ (b c p q σ : ℝ) (n : ℕ),
    nonsaturatedErrorBenchmark b c p q σ n =
      errorConstantC3 b c p q * (((σ ^ 2) / (n : ℝ)) ^ ((q - 1) / (p + q))))

#check (_root_.TikhonovEstimation.criticalErrorBenchmark_apply :
  ∀ (c p σ : ℝ) (βe : ℕ → ℝ) (n : ℕ),
    criticalErrorBenchmark c p σ βe n =
      errorConstantC4 c p * (σ ^ 2 / (n : ℝ)) * (βe n ^ (-(p + 1) / p)))

#check (_root_.TikhonovEstimation.saturatedErrorBenchmark_apply :
  ∀ (b c p q σ : ℝ) (n : ℕ),
    saturatedErrorBenchmark b c p q σ n =
      errorConstantC5 c p (scalarSourceNormSq b c p q) * (((σ ^ 2) / (n : ℝ)) ^ (2 * p / (3 * p + 1))))

end TikhonovEstimation
