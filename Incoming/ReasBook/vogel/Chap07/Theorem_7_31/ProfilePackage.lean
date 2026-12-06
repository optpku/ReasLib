/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedLCurve

/-!
# Normalized expected curvature profiles

The expected Tikhonov L-curve along a parameter sequence has a common
curvature denominator and two normalized terms. A scalar profile records
pointwise formulas for those terms and the two limits at infinity.
-/

public section

namespace TikhonovExpectedCurve

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The scalar profile for the leading and derivative-dependent normalized
expected curvature terms along `alphaL`, with both scalar sequences tending to zero. -/
abbrev NormalizedCurvatureProfilePackage
    (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) (alphaL : ℕ → ℝ) : Type :=
  NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL

/- vogel | Chap07.Theorem_7_31 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_31.ProfilePackage
The profile packages the pointwise scalar identities for the two normalized terms
and convergence of the two scalar sequences to zero.
-/
#check (_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile :
    MeasureTheory.Measure Ω → (ℕ → H →L[ℝ] F) → (ℕ → ℝ → F →L[ℝ] H) →
      H → (ℕ → Ω → F) → (ℕ → ℝ) → Type)

#check (_root_.TikhonovExpectedCurve.expectedCurvatureDenominatorAlong :
    MeasureTheory.Measure Ω → (ℕ → H →L[ℝ] F) → (ℕ → ℝ → F →L[ℝ] H) →
      H → (ℕ → Ω → F) → (ℕ → ℝ) → ℕ → ℝ)

#check (_root_.TikhonovExpectedCurve.expectedCurvatureDenominatorAlong_apply :
    ∀ (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
      (fTrue : H) (η : ℕ → Ω → F) (alphaL : ℕ → ℝ) (n : ℕ),
      expectedCurvatureDenominatorAlong μ K Rtikh fTrue η alphaL n =
        Real.rpow
          ((expectedResidualSq μ K Rtikh fTrue η n (alphaL n)) ^ 2 +
            (alphaL n) ^ 2 * (expectedSolutionSq μ K Rtikh fTrue η n (alphaL n)) ^ 2)
          (3 / 2 : ℝ))

#check (_root_.TikhonovExpectedCurve.expectedCurvatureLeadingNormalizedAlong :
    MeasureTheory.Measure Ω → (ℕ → H →L[ℝ] F) → (ℕ → ℝ → F →L[ℝ] H) →
      H → (ℕ → Ω → F) → (ℕ → ℝ) → ℕ → ℝ)

#check (_root_.TikhonovExpectedCurve.expectedCurvatureLeadingNormalizedAlong_apply :
    ∀ (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
      (fTrue : H) (η : ℕ → Ω → F) (alphaL : ℕ → ℝ) (n : ℕ),
      expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n =
        (expectedResidualSq μ K Rtikh fTrue η n (alphaL n) *
            expectedSolutionSq μ K Rtikh fTrue η n (alphaL n) *
            (alphaL n * expectedResidualSq μ K Rtikh fTrue η n (alphaL n) +
              (alphaL n) ^ 2 * expectedSolutionSq μ K Rtikh fTrue η n (alphaL n))) /
          expectedCurvatureDenominatorAlong μ K Rtikh fTrue η alphaL n)

#check (_root_.TikhonovExpectedCurve.expectedCurvatureDerivativeNormalizedAlong :
    MeasureTheory.Measure Ω → (ℕ → H →L[ℝ] F) → (ℕ → ℝ → F →L[ℝ] H) →
      H → (ℕ → Ω → F) → (ℕ → ℝ) → ℕ → ℝ)

#check (_root_.TikhonovExpectedCurve.expectedCurvatureDerivativeNormalizedAlong_apply :
    ∀ (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F) (Rtikh : ℕ → ℝ → F →L[ℝ] H)
      (fTrue : H) (η : ℕ → Ω → F) (alphaL : ℕ → ℝ) (n : ℕ),
      expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n =
        (((expectedResidualSq μ K Rtikh fTrue η n (alphaL n) *
              expectedSolutionSq μ K Rtikh fTrue η n (alphaL n)) ^ 2) /
            deriv (expectedSolutionSq μ K Rtikh fTrue η n) (alphaL n)) /
          expectedCurvatureDenominatorAlong μ K Rtikh fTrue η alphaL n)

section

variable (μ : MeasureTheory.Measure Ω) (K : ℕ → H →L[ℝ] F)
variable (Rtikh : ℕ → ℝ → F →L[ℝ] H) (fTrue : H) (η : ℕ → Ω → F) (alphaL : ℕ → ℝ)

#check (_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile.mk
      (μ := μ) (K := K) (Rtikh := Rtikh) (fTrue := fTrue) (η := η) (alphaL := alphaL) :
    ∀ (u z : ℕ → ℝ),
      (∀ n, expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n =
        u n * (1 + u n) / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ)) →
      (∀ n, expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n =
        z n / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ)) →
      Filter.Tendsto u Filter.atTop (nhds (0 : ℝ)) →
      Filter.Tendsto z Filter.atTop (nhds (0 : ℝ)) →
      NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL)

#check (_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile.u :
    NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL → ℕ → ℝ)

#check (_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile.z :
    NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL → ℕ → ℝ)

#check (_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile.leading_profile :
    ∀ (p : NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL) (n : ℕ),
      expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n =
        p.u n * (1 + p.u n) / Real.rpow (1 + p.u n ^ 2) (3 / 2 : ℝ))

#check (_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile.derivative_profile :
    ∀ (p : NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL) (n : ℕ),
      expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n =
        p.z n / Real.rpow (1 + p.u n ^ 2) (3 / 2 : ℝ))

#check (_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile.hu :
    ∀ p : NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL,
      Filter.Tendsto p.u Filter.atTop (nhds (0 : ℝ)))

#check (_root_.TikhonovExpectedCurve.NormalizedCurvatureProfile.hz :
    ∀ p : NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL,
      Filter.Tendsto p.z Filter.atTop (nhds (0 : ℝ)))

end

end TikhonovExpectedCurve
