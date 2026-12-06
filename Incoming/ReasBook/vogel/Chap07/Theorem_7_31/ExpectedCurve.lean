/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedLCurve

/-!
# Expected Tikhonov L-curve

The expected residual energy (7.105) and expected solution energy (7.106)
are integrals of the squared residual and reconstruction norms. Their signed
L-curve curvature gives the corner comparison over positive parameters.
-/

section

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open TikhonovExpectedCurve

#check (_root_.TikhonovExpectedCurve.expectedResidualSq :
    MeasureTheory.Measure Ω → (ℕ → H →L[ℝ] F) → (ℕ → ℝ → F →L[ℝ] H) →
      H → (ℕ → Ω → F) → ℕ → ℝ → ℝ)

#check (_root_.TikhonovExpectedCurve.expectedResidualSq_apply :
    ∀ (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
      (fTrue : H) (η : ℕ → Ω → F) (n : ℕ) (α : ℝ),
      expectedResidualSq μ K Rtikh fTrue η n α =
        ∫ ω, ‖K n (Rtikh n α (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 ∂μ)

#check (_root_.TikhonovExpectedCurve.expectedSolutionSq :
    MeasureTheory.Measure Ω → (ℕ → H →L[ℝ] F) → (ℕ → ℝ → F →L[ℝ] H) →
      H → (ℕ → Ω → F) → ℕ → ℝ → ℝ)

#check (_root_.TikhonovExpectedCurve.expectedSolutionSq_apply :
    ∀ (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
      (fTrue : H) (η : ℕ → Ω → F) (n : ℕ) (α : ℝ),
      expectedSolutionSq μ K Rtikh fTrue η n α =
        ∫ ω, ‖Rtikh n α (K n fTrue + η n ω)‖ ^ 2 ∂μ)

#check (_root_.TikhonovExpectedCurve.expectedCurvature :
    MeasureTheory.Measure Ω → (ℕ → H →L[ℝ] F) → (ℕ → ℝ → F →L[ℝ] H) →
      H → (ℕ → Ω → F) → ℕ → ℝ → ℝ)

#check (_root_.TikhonovExpectedCurve.expectedCurvature_apply :
    ∀ (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
      (fTrue : H) (η : ℕ → Ω → F) (n : ℕ) (α : ℝ),
      expectedCurvature μ K Rtikh fTrue η n α =
        LCurve.curvatureFromEnergies
          (expectedResidualSq μ K Rtikh fTrue η n)
          (expectedSolutionSq μ K Rtikh fTrue η n) α)

/- vogel | Chap07.Theorem_7_31 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_31.ExpectedCurve
Minimizing negated expected curvature over positive competitors is equivalent
to choosing a corner parameter of the expected Tikhonov L-curve at each index.
-/
#check (_root_.TikhonovExpectedCurve.cornerFamily_iff :
    ∀ (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
      (fTrue : H) (η : ℕ → Ω → F) (alphaL : ℕ → ℝ),
      ParameterChoice.IsOptimalParameterFamily
          (fun n α ↦ -(expectedCurvature μ K Rtikh fTrue η n α))
          (fun _ ↦ Set.Ioi (0 : ℝ)) alphaL ↔
        ∀ n, LCurve.IsCornerParameter (expectedCurvature μ K Rtikh fTrue η n) (alphaL n))

end
