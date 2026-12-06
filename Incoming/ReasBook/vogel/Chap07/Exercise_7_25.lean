/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedLCurve.Flatness
import ReasLib.Analysis.SpecialFunctions.Pow

/-!
# Exercise 7.25

The normalized expected-curvature profile uses two energy ratios along the
regularization parameter sequence. A finite spectral regime and mean-square
convergence yield the pointwise identities and both limits.
-/

public section

noncomputable section

namespace TikhonovExpectedCurve

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/- vogel | Chap07.Exercise_7_25 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Exercise_7_25
Exercise 7.25, with explicit sufficient energy hypotheses. The original
samplewise filter assumptions did not control the two required ratios. Here
`FlatnessRegime` supplies a finite Tikhonov spectral model, bounded source
energy, a positive residual noise floor, a resolved mode at the regularization
scale, and `α → 0`, `n α² → 0`. Together with mean-square convergence, these
imply both profile limits rather than assuming either of them.
-/
#check (_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile.ofMeanSquareConvergent :
    ∀ (μ : MeasureTheory.Measure Ω)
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
            (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)),
      NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL)

#check (_root_.Real.rpow_sq_three_halves_of_pos :
    ∀ {R : ℝ}, 0 < R → Real.rpow (R ^ 2) (3 / 2 : ℝ) = R ^ 3)

#check (_root_.LCurve.curvatureDenominator_factor :
    ∀ {R S a : ℝ}, 0 < R →
      Real.rpow (R ^ 2 + a ^ 2 * S ^ 2) (3 / 2 : ℝ) =
        R ^ 3 * Real.rpow (1 + (a * S / R) ^ 2) (3 / 2 : ℝ))

#check (_root_.LCurve.leadingCurvature_eq_profile :
    ∀ {R S a : ℝ}, 0 < R →
      R * S * (a * R + a ^ 2 * S) / Real.rpow (R ^ 2 + a ^ 2 * S ^ 2) (3 / 2 : ℝ) =
        (a * S / R) * (1 + a * S / R) / Real.rpow (1 + (a * S / R) ^ 2) (3 / 2 : ℝ))

#check (_root_.LCurve.derivativeCurvature_eq_profile :
    ∀ {R S d a : ℝ}, 0 < R →
      ((R * S) ^ 2 / d) / Real.rpow (R ^ 2 + a ^ 2 * S ^ 2) (3 / 2 : ℝ) =
        (S ^ 2 / (R * d)) / Real.rpow (1 + (a * S / R) ^ 2) (3 / 2 : ℝ))

#check (_root_.TikhonovExpectedCurve.expectedResidualSq_nonnegative :
    ∀ (μ : MeasureTheory.Measure Ω)
      (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
      (fTrue : H) (η : ℕ → Ω → F) (n : ℕ) (α : ℝ),
      0 ≤ expectedResidualSq μ K Rtikh fTrue η n α)

#check (_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile.ofMeanSquareConvergent_u :
    ∀ (μ : MeasureTheory.Measure Ω)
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
            (TikhonovEstimation.expectedObjective μ K Rtikh fTrue η) alphaL)),
      (NormalizedCurvatureProfile.ofMeanSquareConvergent μ K fTrue Rtikh η alphaL h_regime h_ms).u =
        fun n ↦
          alphaL n * expectedSolutionSq μ K Rtikh fTrue η n (alphaL n) /
            expectedResidualSq μ K Rtikh fTrue η n (alphaL n))

/-- The two scalar sequences for normalized expected curvature, with their
pointwise curvature formulas and limits along `alphaL`. -/
abbrev _root_.NormalizedCurvatureProfilePackage
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H)
    (η : ℕ → Ω → F)
    (alphaL : ℕ → ℝ) : Type :=
  NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL

/-- The normalized expected-curvature profile in the source package notation. -/
@[expose] def profilePackage_of_meanSquareConvergent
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
    _root_.NormalizedCurvatureProfilePackage μ K Rtikh fTrue η alphaL :=
  NormalizedCurvatureProfile.ofMeanSquareConvergent μ K fTrue Rtikh η alphaL h_regime h_ms

end TikhonovExpectedCurve
