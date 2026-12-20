/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedLCurve
public import ReasLib.Analysis.InverseProblems.ParameterChoice
public import ReasLib.Analysis.InverseProblems.Tikhonov.EnergyBounds
public import ReasLib.Analysis.InverseProblems.Tikhonov.Objective

/-!
# Flatness of the expected Tikhonov L-curve

A finite spectral flatness regime and mean-square convergence give a normalized
curvature profile along the regularization parameter sequence. The two scalar
ratios give pointwise formulas for the curvature terms and tend to zero.
-/

public section

noncomputable section

namespace TikhonovExpectedCurve

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace NormalizedCurvatureProfile

/-- Construct the normalized expected-curvature profile from mean-square convergence
along `alphaL` in a finite Tikhonov spectral flatness regime. The regime supplies
bounded source energy, a positive residual noise floor, a resolved mode at the
regularization scale, and the limits `α → 0` and `n α² → 0`. The profile gives
both pointwise curvature identities and both scalar limits. -/
@[expose] def ofMeanSquareConvergent
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (fTrue : H)
    (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (η : ℕ → Ω → F)
    (alphaL : ℕ → ℝ)
    (h_regime : EnergyBounds.FlatnessRegime
      (expectedResidualSq μ K Rtikh fTrue η)
      (expectedSolutionSq μ K Rtikh fTrue η)
      (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
    (h_ms :
      ParameterChoice.IsMeanSquareConvergent
        (TikhonovEstimation.objectiveAlong
          (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)) :
    NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL :=
  let u : ℕ → ℝ := fun n ↦
    alphaL n * expectedSolutionSq μ K Rtikh fTrue η n (alphaL n) /
      expectedResidualSq μ K Rtikh fTrue η n (alphaL n)
  let z : ℕ → ℝ := fun n ↦
    (expectedSolutionSq μ K Rtikh fTrue η n (alphaL n)) ^ 2 /
      (expectedResidualSq μ K Rtikh fTrue η n (alphaL n) *
        deriv (expectedSolutionSq μ K Rtikh fTrue η n) (alphaL n))
  { u := u
    z := z
    leading_profile := by
      -- The leading profile is an algebraic consequence of `u = α * S / R`.
      intro n
      rw [expectedCurvatureLeadingNormalizedAlong_apply,
        expectedCurvatureDenominatorAlong_apply]
      rcases eq_or_lt_of_le
        (expectedResidualSq_nonnegative μ K Rtikh fTrue η n (alphaL n)) with hR0 | hRpos
      · simp only [u]
        rw [← hR0]
        simp
      · exact LCurve.leadingCurvature_eq_profile hRpos
    derivative_profile := by
      -- The derivative profile is the same computation with `z = S ^ 2 / (R * d)`.
      intro n
      rw [expectedCurvatureDerivativeNormalizedAlong_apply,
        expectedCurvatureDenominatorAlong_apply]
      rcases eq_or_lt_of_le
        (expectedResidualSq_nonnegative μ K Rtikh fTrue η n (alphaL n)) with hR0 | hRpos
      · simp only [z]
        rw [← hR0]
        simp
      · exact LCurve.derivativeCurvature_eq_profile hRpos
    hu := (EnergyBounds.profiles_tendsto_zero h_regime
      (h_ms.tendsto_zero.congr' (Filter.Eventually.of_forall fun n ↦
        TikhonovEstimation.objectiveAlong_apply _ _ n))).1
    hz := (EnergyBounds.profiles_tendsto_zero h_regime
      (h_ms.tendsto_zero.congr' (Filter.Eventually.of_forall fun n ↦
        TikhonovEstimation.objectiveAlong_apply _ _ n))).2 }

/-- The leading profile is the sequence of parameter times expected solution
energy divided by expected residual energy. -/
theorem ofMeanSquareConvergent_u
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (fTrue : H)
    (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (η : ℕ → Ω → F)
    (alphaL : ℕ → ℝ)
    (h_regime : EnergyBounds.FlatnessRegime
      (expectedResidualSq μ K Rtikh fTrue η)
      (expectedSolutionSq μ K Rtikh fTrue η)
      (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
    (h_ms :
      ParameterChoice.IsMeanSquareConvergent
        (TikhonovEstimation.objectiveAlong
          (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)) :
    (ofMeanSquareConvergent μ K fTrue Rtikh η alphaL h_regime h_ms).u =
      fun n ↦
        alphaL n * expectedSolutionSq μ K Rtikh fTrue η n (alphaL n) /
          expectedResidualSq μ K Rtikh fTrue η n (alphaL n) :=
  rfl

/-- The derivative-dependent profile is the sequence of squared expected solution
energy divided by expected residual energy times the signed solution-energy derivative. -/
theorem ofMeanSquareConvergent_z
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (fTrue : H)
    (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (η : ℕ → Ω → F)
    (alphaL : ℕ → ℝ)
    (h_regime : EnergyBounds.FlatnessRegime
      (expectedResidualSq μ K Rtikh fTrue η)
      (expectedSolutionSq μ K Rtikh fTrue η)
      (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
    (h_ms :
      ParameterChoice.IsMeanSquareConvergent
        (TikhonovEstimation.objectiveAlong
          (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)) :
    (ofMeanSquareConvergent μ K fTrue Rtikh η alphaL h_regime h_ms).z =
      fun n ↦
        (expectedSolutionSq μ K Rtikh fTrue η n (alphaL n)) ^ 2 /
          (expectedResidualSq μ K Rtikh fTrue η n (alphaL n) *
            deriv (expectedSolutionSq μ K Rtikh fTrue η n) (alphaL n)) :=
  rfl

end NormalizedCurvatureProfile

variable (μ : MeasureTheory.Measure Ω)
variable (K : ℕ → H →L[ℝ] F)
variable (Rtikh : ℕ → ℝ → F →L[ℝ] H)
variable (fTrue : H)
variable (η : ℕ → Ω → F)
variable (alphaL : ℕ → ℝ)

/-- The leading normalized expected curvature term along `alphaL` tends to
zero if it agrees pointwise with the leading scalar profile of a sequence `u`
that tends to zero. -/
theorem leadingNormalizedAlong_tendsto_zero_of_profile {u : ℕ → ℝ}
    (h_profile :
      ∀ n,
        expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n =
          u n * (1 + u n) / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
    (hu : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto
      (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
      Filter.atTop (nhds (0 : ℝ)) := by
  have h_eq :
      expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL =
        fun n ↦ u n * (1 + u n) / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ) := by
    -- Package the pointwise profile identity into a function equality once.
    funext n
    exact h_profile n
  -- Reuse the scalar profile limit after rewriting the concrete normalized term.
  simpa [h_eq] using LCurve.leadingCurvatureProfile_tendsto_zero (u := u) hu

/-- The derivative-dependent normalized expected curvature term along `alphaL`
tends to zero if it agrees pointwise with the scalar quotient profile and both
profile sequences `u` and `z` tend to zero. -/
theorem derivativeNormalizedAlong_tendsto_zero_of_profile {u z : ℕ → ℝ}
    (h_profile :
      ∀ n,
        expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n =
          z n / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
    (hu : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ)))
    (hz : Filter.Tendsto z Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto
      (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
      Filter.atTop (nhds (0 : ℝ)) := by
  have h_eq :
      expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL =
        fun n ↦ z n / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ) := by
    -- Package the pointwise profile identity into a function equality once.
    funext n
    exact h_profile n
  -- Reuse the scalar profile limit after rewriting the concrete normalized term.
  simpa [h_eq] using LCurve.derivativeCurvatureProfile_tendsto_zero (u := u) (z := z) hu hz

/-- Both normalized expected curvature terms along `alphaL` tend to zero
given their respective pointwise scalar formulas and the limits `u → 0`
and `z → 0`. -/
theorem normalizedTerms_tendsto_zero_of_profiles {u z : ℕ → ℝ}
    (h_leading_profile :
      ∀ n,
        expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n =
          u n * (1 + u n) / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
    (h_derivative_profile :
      ∀ n,
        expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n =
          z n / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
    (hu : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ)))
    (hz : Filter.Tendsto z Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto
        (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) :=
  ⟨leadingNormalizedAlong_tendsto_zero_of_profile μ K Rtikh fTrue η alphaL h_leading_profile hu,
    derivativeNormalizedAlong_tendsto_zero_of_profile μ K Rtikh fTrue η alphaL
      h_derivative_profile hu hz⟩

variable {μ K Rtikh fTrue η alphaL} in
/-- A normalized curvature profile gives convergence to zero of both normalized
expected curvature terms via its pointwise formulas and vanishing scalar ratios. -/
theorem NormalizedCurvatureProfile.normalizedTerms_tendsto_zero
    (profile : NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL) :
    Filter.Tendsto
        (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) :=
  normalizedTerms_tendsto_zero_of_profiles μ K Rtikh fTrue η alphaL
    profile.leading_profile profile.derivative_profile profile.hu profile.hz

/-- In a finite spectral flatness regime, mean-square convergence along a
positive sequence of pointwise expected L-curve corners forces both normalized
expected curvature terms to tend to zero. The corner and positivity hypotheses
specify the parameter choice, and the proof uses the regime and mean-square limit. -/
theorem normalizedTerms_tendsto_zero_of_cornerMeanSquareConvergent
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
    Filter.Tendsto
        (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)) :=
  (NormalizedCurvatureProfile.ofMeanSquareConvergent μ K fTrue Rtikh η alphaL
    h_regime h_ms).normalizedTerms_tendsto_zero

/-- If the leading and derivative-dependent normalized expected-curvature terms
both tend to zero along `alphaL`, then the signed expected curvature tends to zero
along the same sequence. -/
theorem expectedCurvatureAlong_tendsto_zero_of_normalizedTerms
    (h_leading :
      Filter.Tendsto
        (expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ)))
    (h_derivative :
      Filter.Tendsto
        (expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL)
        Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto
      (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n))
      Filter.atTop (nhds (0 : ℝ)) := by
  have h_sum :
      Filter.Tendsto
        (fun n ↦
          expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n +
            expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n)
        Filter.atTop (nhds (0 : ℝ)) := by
    -- Add the two vanishing normalized terms before applying the outer minus sign.
    simpa using h_leading.add h_derivative
  have h_neg :
      Filter.Tendsto
        (fun n ↦
          -(expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n +
            expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n))
        Filter.atTop (nhds (0 : ℝ)) := by
    -- Negating a sequence that tends to `0` preserves the limit.
    simpa using h_sum.neg
  -- Rewrite the curvature sequence once into the normalized-term normal form.
  rw [expectedCurvatureAlong_eq_neg_add]
  exact h_neg

/-- For a positive sequence of pointwise corners of the expected Tikhonov L-curve,
mean-square convergence in a finite spectral flatness regime forces the attained
expected curvature to tend to zero. -/
theorem expectedCurvatureAlong_tendsto_zero_of_meanSquareConvergent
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
      (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n))
      Filter.atTop (nhds (0 : ℝ)) := by
  obtain ⟨h_leading, h_derivative⟩ :=
    normalizedTerms_tendsto_zero_of_cornerMeanSquareConvergent
      μ K Rtikh fTrue η alphaL h_corner h_alpha_pos h_regime h_ms
  exact
    expectedCurvatureAlong_tendsto_zero_of_normalizedTerms
      μ K Rtikh fTrue η alphaL h_leading h_derivative

/-- Let `alphaL` be a positive sequence of pointwise corners of the expected
Tikhonov L-curve in a finite spectral flatness regime. If the attained signed
curvature fails to tend to zero, then the expected squared reconstruction error
fails to tend to zero. The regime supplies a positive residual noise floor, a
resolved spectral mode at the parameter scale, and the limits `α → 0` and
`n α² → 0`. -/
theorem meanSquareNonconvergent_of_cornerCurvature_not_tendsto_zero
    (h_corner :
      ∀ n,
        LCurve.IsCornerParameter
          (expectedCurvature μ K Rtikh fTrue η n) (alphaL n))
    (h_alpha_pos : ∀ n, 0 < alphaL n)
    (h_regime : EnergyBounds.FlatnessRegime
      (expectedResidualSq μ K Rtikh fTrue η)
      (expectedSolutionSq μ K Rtikh fTrue η)
      (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
    (h_curvature :
      ¬ Filter.Tendsto
        (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n))
        Filter.atTop (nhds (0 : ℝ))) :
    ParameterChoice.IsMeanSquareNonconvergent
      (TikhonovEstimation.objectiveAlong
        (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL) := by
  exact ParameterChoice.isMeanSquareNonconvergent_of_not_meanSquareConvergent
    (Function.mt
      (expectedCurvatureAlong_tendsto_zero_of_meanSquareConvergent
        μ K Rtikh fTrue η alphaL h_corner h_alpha_pos h_regime)
      h_curvature)

/-- Suppose the positive parameters `alphaL` minimize negated expected Tikhonov
L-curve curvature over the positive parameters at each index. In a finite
spectral flatness regime, failure of the attained curvature to tend to zero
implies mean-square nonconvergence. The explicit positivity assumption gives
membership in the competitor set. -/
theorem meanSquareNonconvergent_of_cornerFamily_curvature_not_tendsto_zero
    (h_corner :
      ParameterChoice.IsOptimalParameterFamily
        (fun n α ↦ -(expectedCurvature μ K Rtikh fTrue η n α))
        (fun _ ↦ Set.Ioi (0 : ℝ)) alphaL)
    (h_alpha_pos : ∀ n, 0 < alphaL n)
    (h_regime : EnergyBounds.FlatnessRegime
      (expectedResidualSq μ K Rtikh fTrue η)
      (expectedSolutionSq μ K Rtikh fTrue η)
      (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)
    (h_curvature :
      ¬ Filter.Tendsto
        (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n))
        Filter.atTop (nhds (0 : ℝ))) :
    ParameterChoice.IsMeanSquareNonconvergent
      (TikhonovEstimation.objectiveAlong
        (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL) := by
  have h_pointwise_corner :
      ∀ n,
        LCurve.IsCornerParameter
          (expectedCurvature μ K Rtikh fTrue η n) (alphaL n) := by
    -- Translate the optimal-family owner back to the pointwise corner condition.
    exact (cornerFamily_iff μ K Rtikh fTrue η alphaL).mp h_corner
  exact
    meanSquareNonconvergent_of_cornerCurvature_not_tendsto_zero
      μ K Rtikh fTrue η alphaL h_pointwise_corner h_alpha_pos h_regime h_curvature

end TikhonovExpectedCurve
