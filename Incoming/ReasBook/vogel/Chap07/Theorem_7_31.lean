/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedLCurve.Flatness

/-!
# Theorem 7.31: Expected L-curve corners and mean-square nonconvergence

The checks record the curvature limit and the nonconvergence criterion in the
finite spectral flatness regime, including its optimal-family formulation.
-/

open TikhonovExpectedCurve

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (μ : MeasureTheory.Measure Ω)
variable (K : ℕ → H →L[ℝ] F)
variable (Rtikh : ℕ → ℝ → F →L[ℝ] H)
variable (fTrue : H)
variable (η : ℕ → Ω → F)
variable (alphaL : ℕ → ℝ)

/- If mean-square convergence forces the expected curvature to tend to zero,
then failure of that curvature limit rules out mean-square convergence. -/
#check (_root_.Function.mt :
    (h_curvature_of_convergent :
      ParameterChoice.IsMeanSquareConvergent
        (TikhonovEstimation.objectiveAlong
          (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL) →
      Filter.Tendsto
        (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n))
        Filter.atTop (nhds (0 : ℝ))) →
    (h_curvature :
      ¬ Filter.Tendsto
        (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n))
        Filter.atTop (nhds (0 : ℝ))) →
    ¬ ParameterChoice.IsMeanSquareConvergent
        (TikhonovEstimation.objectiveAlong
          (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL))

/- Negated convergence of the expected squared reconstruction error gives
mean-square nonconvergence of that same sequence. -/
#check (_root_.ParameterChoice.isMeanSquareNonconvergent_of_not_meanSquareConvergent :
    (h_not_ms :
      ¬ ParameterChoice.IsMeanSquareConvergent
          (TikhonovEstimation.objectiveAlong
            (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)) →
    ParameterChoice.IsMeanSquareNonconvergent
      (TikhonovEstimation.objectiveAlong
        (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL))

end

#check (@_root_.TikhonovExpectedCurve.expectedCurvatureAlong_tendsto_zero_of_normalizedTerms :
    ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F)
      (Rtikh : ℕ → ℝ → F →L[ℝ] H) (fTrue : H) (η : ℕ → Ω → F)
      (alphaL : ℕ → ℝ)
      (_h_leading :
        Filter.Tendsto
          (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
          Filter.atTop (nhds (0 : ℝ)))
      (_h_derivative :
        Filter.Tendsto
          (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
          Filter.atTop (nhds (0 : ℝ))),
      Filter.Tendsto
        (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n))
        Filter.atTop (nhds (0 : ℝ)))

#check (@_root_.TikhonovExpectedCurve.expectedCurvatureAlong_tendsto_zero_of_meanSquareConvergent :
    ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F)
      (Rtikh : ℕ → ℝ → F →L[ℝ] H) (fTrue : H) (η : ℕ → Ω → F)
      (alphaL : ℕ → ℝ)
      (_h_corner :
        ∀ n,
          LCurve.IsCornerParameter
            (expectedCurvature μ K Rtikh fTrue η n) (alphaL n))
      (_h_alpha_pos : ∀ n, 0 < alphaL n)
      (_h_regime : EnergyBounds.FlatnessRegime
        (expectedResidualSq μ K Rtikh fTrue η)
        (expectedSolutionSq μ K Rtikh fTrue η)
        (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
      (_h_ms :
        ParameterChoice.IsMeanSquareConvergent
          (TikhonovEstimation.objectiveAlong
            (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)),
      Filter.Tendsto
        (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n))
        Filter.atTop (nhds (0 : ℝ)))

/- vogel | Chap07.Theorem_7_31 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_31
thm_7_31. Theorem 7.31. For a positive sequence of expected Tikhonov L-curve
corners, failure of the attained curvature to tend to zero implies failure of
the expected squared reconstruction error to tend to zero.

The energy hypotheses used by Exercise 7.25 are explicit in `FlatnessRegime`:
a finite spectral energy model, a positive residual noise floor, a resolved mode
`α ≤ λ ≤ 2α`, and the limits `α → 0` and `n α² → 0`. The positivity hypothesis
places the selected parameters in `Set.Ioi 0`, since `IsMaxOn` only compares
with points in the set. -/
#check (@_root_.TikhonovExpectedCurve.meanSquareNonconvergent_of_cornerCurvature_not_tendsto_zero :
    ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F)
      (Rtikh : ℕ → ℝ → F →L[ℝ] H) (fTrue : H) (η : ℕ → Ω → F)
      (alphaL : ℕ → ℝ)
      (_h_corner :
        ∀ n,
          LCurve.IsCornerParameter
            (expectedCurvature μ K Rtikh fTrue η n) (alphaL n))
      (_h_alpha_pos : ∀ n, 0 < alphaL n)
      (_h_regime : EnergyBounds.FlatnessRegime
        (expectedResidualSq μ K Rtikh fTrue η)
        (expectedSolutionSq μ K Rtikh fTrue η)
        (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
      (_h_curvature :
        ¬ Filter.Tendsto
          (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n))
          Filter.atTop (nhds (0 : ℝ))),
      ParameterChoice.IsMeanSquareNonconvergent
        (TikhonovEstimation.objectiveAlong
          (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL))

#check (@_root_.TikhonovExpectedCurve.meanSquareNonconvergent_of_cornerFamily_curvature_not_tendsto_zero :
    ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F)
      (Rtikh : ℕ → ℝ → F →L[ℝ] H) (fTrue : H) (η : ℕ → Ω → F)
      (alphaL : ℕ → ℝ)
      (_h_corner :
        ParameterChoice.IsOptimalParameterFamily
          (fun n α ↦ -(expectedCurvature μ K Rtikh fTrue η n α))
          (fun _ ↦ Set.Ioi (0 : ℝ)) alphaL)
      (_h_alpha_pos : ∀ n, 0 < alphaL n)
      (_h_regime : EnergyBounds.FlatnessRegime
        (expectedResidualSq μ K Rtikh fTrue η)
        (expectedSolutionSq μ K Rtikh fTrue η)
        (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
      (_h_curvature :
        ¬ Filter.Tendsto
          (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n))
          Filter.atTop (nhds (0 : ℝ))),
      ParameterChoice.IsMeanSquareNonconvergent
        (TikhonovEstimation.objectiveAlong
          (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL))
