/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedEstimationError
public import ReasLib.Analysis.InverseProblems.Nullspace
public import ReasLib.Analysis.InverseProblems.NoiseAmplification
public import ReasLib.Analysis.InverseProblems.TSVD.PredictiveRisk

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/- vogel | Chap07.Theorem_7_18 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_18.PredictiveRisk -/
#check (_root_.TsvdEstimation.expectedPredictiveRiskObjective :
  (μ : MeasureTheory.Measure Ω) → (K : ℕ → H →L[ℝ] F) → (R : ℕ → ℕ → F →L[ℝ] H) →
    (fTrue : H) → (η : ℕ → Ω → F) → ℕ → ℕ → ℝ)

#check (_root_.TsvdEstimation.expectedPredictiveRiskObjective_apply :
  ∀ (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (R : ℕ → ℕ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) (n m : ℕ),
    _root_.TsvdEstimation.expectedPredictiveRiskObjective μ K R fTrue η n m =
      ∫ ω,
        ‖K n (_root_.FilterRegularization.estimationError (R n m) (K n) fTrue (η n ω))‖ ^ 2 /
          (n : ℝ) ∂μ)

end
