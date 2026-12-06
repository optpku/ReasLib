/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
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
namespace NormalizedCurvatureProfile

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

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
end TikhonovExpectedCurve
