/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedLCurve.Flatness

/-!
# Flatness of the expected L-curve at corner parameters

The finite spectral construction from Exercise 7.25 gives normalized
expected curvature profiles. In this regime, mean-square convergence along
a positive corner sequence implies convergence of both normalized curvature
terms to zero, as used in Theorem 7.31 of Vogel's
*Computational Methods for Inverse Problems*.

The expected residual and solution energies are integrals of squared norms.
The signed expected curvature is the negative sum of the two normalized
terms. Their pointwise scalar profiles have a common denominator tending to
one and numerators tending to zero.
-/

public section

noncomputable section

namespace TikhonovExpectedCurve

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

/-- The signed expected curvature along `alphaL` is the negative sum of
its two normalized terms. -/
theorem expectedCurvatureAlong_eq_normalizedTerms :
    (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n)) =
      fun n ↦
        -(expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n +
          expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n) :=
  expectedCurvatureAlong_eq_neg_add μ K Rtikh fTrue η alphaL

/-- The Exercise 7.25 construction under the explicit finite spectral regime.
The corner and positivity hypotheses specify the parameter choice. The energy
estimates give flatness along any parameter sequence in the regime with
mean-square convergence. -/
@[expose] def sourceProfilePackage_of_cornerMeanSquareConvergent
    (_h_corner :
      ∀ n,
        LCurve.IsCornerParameter
          (expectedCurvature μ K Rtikh fTrue η n) (alphaL n))
    (_h_alpha_pos : ∀ n, 0 < alphaL n)
    (h_regime : EnergyBounds.FlatnessRegime
      (expectedResidualSq μ K Rtikh fTrue η)
      (expectedSolutionSq μ K Rtikh fTrue η)
      (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
    (h_ms :
      ParameterChoice.IsMeanSquareConvergent
        (TikhonovEstimation.objectiveAlong
          (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)) :
    NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL :=
  NormalizedCurvatureProfile.ofMeanSquareConvergent μ K fTrue Rtikh η alphaL h_regime h_ms

/-- In the finite spectral flatness regime, mean-square convergence at
positive expected L-curve corners makes both normalized curvature terms tend
to zero. -/
theorem normalizedCurvatureTerms_tendsto_zero_of_cornerMeanSquareConvergent
    (h_corner :
      ∀ n,
        LCurve.IsCornerParameter
          (expectedCurvature μ K Rtikh fTrue η n) (alphaL n))
    (h_alpha_pos : ∀ n, 0 < alphaL n)
    (h_regime : EnergyBounds.FlatnessRegime
      (expectedResidualSq μ K Rtikh fTrue η)
      (expectedSolutionSq μ K Rtikh fTrue η)
      (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
    (h_ms :
      ParameterChoice.IsMeanSquareConvergent
        (TikhonovEstimation.objectiveAlong
          (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)) :
    Filter.Tendsto
        (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) :=
  normalizedTerms_tendsto_zero_of_cornerMeanSquareConvergent
    μ K Rtikh fTrue η alphaL h_corner h_alpha_pos h_regime h_ms

end

/- vogel | Chap07.Theorem_7_31 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_31.Flatness
Both normalized expected curvature terms vanish in the limit under the
finite spectral regime and mean-square convergence along positive corners.
-/
#check (@_root_.TikhonovExpectedCurve.normalizedTerms_tendsto_zero_of_cornerMeanSquareConvergent :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (alphaL : ℕ → ℝ)
    (_ :
      ∀ n,
        LCurve.IsCornerParameter
          (expectedCurvature μ K Rtikh fTrue η n) (alphaL n))
    (_ : ∀ n, 0 < alphaL n)
    (_ : EnergyBounds.FlatnessRegime
      (expectedResidualSq μ K Rtikh fTrue η)
      (expectedSolutionSq μ K Rtikh fTrue η)
      (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
    (_ :
      ParameterChoice.IsMeanSquareConvergent
        (TikhonovEstimation.objectiveAlong
          (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)),
    Filter.Tendsto
        (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)))

#check (@_root_.TikhonovExpectedCurve.expectedCurvatureAlong_eq_neg_add :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (alphaL : ℕ → ℝ),
    (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n)) =
      fun n ↦
        -(expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n +
          expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n))

#check (@_root_.TikhonovExpectedCurve.expectedResidualSq_nonnegative :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (n : ℕ) (α : ℝ),
    0 ≤ expectedResidualSq μ K Rtikh fTrue η n α)

#check (@_root_.TikhonovExpectedCurve.expectedSolutionSq_nonnegative :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (n : ℕ) (α : ℝ),
    0 ≤ expectedSolutionSq μ K Rtikh fTrue η n α)

#check (@_root_.LCurve.leadingCurvatureProfile_tendsto_zero :
  ∀ {u : ℕ → ℝ}
    (_ : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ))),
    Filter.Tendsto
      (fun n ↦ u n * (1 + u n) / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
      Filter.atTop (nhds (0 : ℝ)))

#check (@_root_.LCurve.derivativeCurvatureProfile_tendsto_zero :
  ∀ {u z : ℕ → ℝ}
    (_ : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ)))
    (_ : Filter.Tendsto z Filter.atTop (nhds (0 : ℝ))),
    Filter.Tendsto
      (fun n ↦ z n / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
      Filter.atTop (nhds (0 : ℝ)))

#check (@_root_.TikhonovExpectedCurve.leadingNormalizedAlong_tendsto_zero_of_profile :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (alphaL : ℕ → ℝ)
    {u : ℕ → ℝ}
    (_ :
      ∀ n,
        expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n =
          u n * (1 + u n) / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
    (_ : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ))),
    Filter.Tendsto
      (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
      Filter.atTop (nhds (0 : ℝ)))

#check (@_root_.TikhonovExpectedCurve.derivativeNormalizedAlong_tendsto_zero_of_profile :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (alphaL : ℕ → ℝ)
    {u z : ℕ → ℝ}
    (_ :
      ∀ n,
        expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n =
          z n / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
    (_ : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ)))
    (_ : Filter.Tendsto z Filter.atTop (nhds (0 : ℝ))),
    Filter.Tendsto
      (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
      Filter.atTop (nhds (0 : ℝ)))

#check (@_root_.TikhonovExpectedCurve.normalizedTerms_tendsto_zero_of_profiles :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F)
    (alphaL : ℕ → ℝ)
    {u z : ℕ → ℝ}
    (_ :
      ∀ n,
        expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n =
          u n * (1 + u n) / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
    (_ :
      ∀ n,
        expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n =
          z n / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
    (_ : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ)))
    (_ : Filter.Tendsto z Filter.atTop (nhds (0 : ℝ))),
    Filter.Tendsto
        (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)))

#check (@_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile.normalizedTerms_tendsto_zero :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : MeasureTheory.Measure Ω} {K : ℕ → H →L[ℝ] F} {Rtikh : ℕ → ℝ → F →L[ℝ] H}
    {fTrue : H} {η : ℕ → Ω → F} {alphaL : ℕ → ℝ}
    (_ : NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL),
    Filter.Tendsto
        (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)))

end TikhonovExpectedCurve
