/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.EstimationObjective
public import ReasLib.Analysis.InverseProblems.TSVD.ErrorBenchmark

/-!
# TSVD expected-error profiles

The expected squared estimation-error objective is evaluated along a family
of truncation indices. Equation (7.64) gives the explicit benchmark profile.
-/

universe u v w

section Objective

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

#check (_root_.TsvdEstimation.expectedSqErrorAlong :
  (μ : MeasureTheory.Measure Ω) → (K : ℕ → H →L[ℝ] F) →
    (R : ℕ → ℕ → F →L[ℝ] H) → (fTrue : H) → (η : ℕ → Ω → F) →
    (m : ℕ → ℕ) → ℕ → ℝ)

/- vogel | Chap07.Theorem_7_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_16.ExpectedError -/
#check (_root_.TsvdEstimation.expectedSqErrorAlong_apply :
  ∀ (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) (m : ℕ → ℕ) (n : ℕ),
    _root_.TsvdEstimation.expectedSqErrorAlong μ K R fTrue η m n =
      _root_.TsvdEstimation.expectedSqErrorObjective μ K R fTrue η n (m n))

end Objective

section Benchmark

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

#check (_root_.TsvdEstimation.optimalErrorBenchmark :
  (K : ℕ → H →L[ℝ] F) → (fTrue : H) → (b c p q σ : ℝ) → ℕ → ℝ)

#check (_root_.TsvdEstimation.optimalErrorBenchmark_apply :
  ∀ (K : ℕ → H →L[ℝ] F) (fTrue : H) (b c p q σ : ℝ) (n : ℕ),
    _root_.TsvdEstimation.optimalErrorBenchmark K fTrue b c p q σ n =
      ‖_root_.FilterRegularization.nullspaceComponent (K n) fTrue‖ ^ 2 +
        _root_.TsvdEstimation.optimalErrorConstant b c p q *
          (((σ ^ 2) / (n : ℝ)) ^ ((q - 1) / (p + q))))

end Benchmark
