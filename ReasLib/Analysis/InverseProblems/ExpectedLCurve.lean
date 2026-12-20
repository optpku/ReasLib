/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import ReasLib.Analysis.InverseProblems.LCurve
public import ReasLib.Optimization.Optimality.OptimalFamily

/-!
# Expected Tikhonov L-curve

For each data size and regularization parameter, the expected L-curve uses
the mean squared data residual and the mean squared reconstruction norm.
The signed curvature formula uses these energies and the parameter derivative
of the solution energy. A normalized profile expresses the curvature along
a parameter sequence as the negative sum of two terms with a shared
denominator, determined by scalar sequences tending to zero.

Minimizing negative expected curvature over positive competitors is equivalent
to the pointwise corner comparison at each data size.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

namespace TikhonovExpectedCurve

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
variable (K : ℕ → H →L[ℝ] F)
variable (Rtikh : ℕ → ℝ → F →L[ℝ] H)
variable (fTrue : H) (η : ℕ → Ω → F)

/-- The expected residual energy of the Tikhonov L-curve is the integral of the squared
residual norm for the noisy datum at data size `n` and parameter `α`. -/
@[expose] def expectedResidualSq : ℕ → ℝ → ℝ :=
  fun n α ↦
    ∫ ω, ‖K n (Rtikh n α (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 ∂μ

omit [CompleteSpace H] [CompleteSpace F] [MeasureTheory.IsProbabilityMeasure μ] in
/-- The expected residual energy at `n` and `α` equals the integral of the squared residual norm. -/
theorem expectedResidualSq_apply (n : ℕ) (α : ℝ) :
    expectedResidualSq μ K Rtikh fTrue η n α =
      ∫ ω, ‖K n (Rtikh n α (K n fTrue + η n ω)) - (K n fTrue + η n ω)‖ ^ 2 ∂μ := by
  -- Expose the owner wrapper once to recover the defining integral.
  rfl

omit [CompleteSpace H] [CompleteSpace F] [MeasureTheory.IsProbabilityMeasure μ] in
/-- The expected residual energy at `n` and `α` is nonnegative because it is the
integral of a squared norm. -/
theorem expectedResidualSq_nonnegative (n : ℕ) (α : ℝ) :
    0 ≤ expectedResidualSq μ K Rtikh fTrue η n α := by
  rw [expectedResidualSq_apply]
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- The expected solution energy of the Tikhonov L-curve is the integral of the squared
norm of the reconstruction from noisy data at data size `n` and parameter `α`. -/
@[expose] def expectedSolutionSq : ℕ → ℝ → ℝ :=
  fun n α ↦
    ∫ ω, ‖Rtikh n α (K n fTrue + η n ω)‖ ^ 2 ∂μ

omit [CompleteSpace H] [CompleteSpace F] [MeasureTheory.IsProbabilityMeasure μ] in
/-- The expected solution energy at `n` and `α` equals the integral of the squared reconstruction norm. -/
theorem expectedSolutionSq_apply (n : ℕ) (α : ℝ) :
    expectedSolutionSq μ K Rtikh fTrue η n α =
      ∫ ω, ‖Rtikh n α (K n fTrue + η n ω)‖ ^ 2 ∂μ := by
  -- Expose the owner wrapper once to recover the defining integral.
  rfl

omit [CompleteSpace H] [CompleteSpace F] [MeasureTheory.IsProbabilityMeasure μ] in
/-- The expected solution energy at `n` and `α` is nonnegative because it
is the integral of the squared reconstruction norm. -/
theorem expectedSolutionSq_nonnegative (n : ℕ) (α : ℝ) :
    0 ≤ expectedSolutionSq μ K Rtikh fTrue η n α := by
  rw [expectedSolutionSq_apply]
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- At each data size, apply the signed L-curve curvature formula to the expected residual
and solution energies, using the parameter derivative of the expected solution energy. -/
@[expose] def expectedCurvature : ℕ → ℝ → ℝ :=
  fun n α ↦
    LCurve.curvatureFromEnergies
      (expectedResidualSq μ K Rtikh fTrue η n)
      (expectedSolutionSq μ K Rtikh fTrue η n) α

omit [CompleteSpace H] [CompleteSpace F] [MeasureTheory.IsProbabilityMeasure μ] in
/-- The expected curvature at `n` and `α` is the signed energy formula evaluated at `α`. -/
theorem expectedCurvature_apply (n : ℕ) (α : ℝ) :
    expectedCurvature μ K Rtikh fTrue η n α =
      LCurve.curvatureFromEnergies
        (expectedResidualSq μ K Rtikh fTrue η n)
        (expectedSolutionSq μ K Rtikh fTrue η n) α := by
  -- Expose the curvature owner once before rewriting through the energy API.
  rfl

section

variable (alphaL : ℕ → ℝ)

/-- The common denominator of the normalized expected curvature at each index
along the regularization parameter sequence `alphaL`. -/
@[expose] def expectedCurvatureDenominatorAlong : ℕ → ℝ :=
  fun n ↦
    Real.rpow
      ((expectedResidualSq μ K Rtikh fTrue η n (alphaL n)) ^ 2 +
        (alphaL n) ^ 2 * (expectedSolutionSq μ K Rtikh fTrue η n (alphaL n)) ^ 2)
      (3 / 2 : ℝ)

omit [CompleteSpace H] [CompleteSpace F] [MeasureTheory.IsProbabilityMeasure μ] in
/-- At index `n`, the common curvature denominator is the three-halves power of
the squared residual energy plus the squared parameter times the squared solution energy. -/
theorem expectedCurvatureDenominatorAlong_apply (n : ℕ) :
    expectedCurvatureDenominatorAlong μ K Rtikh fTrue η alphaL n =
      Real.rpow
        ((expectedResidualSq μ K Rtikh fTrue η n (alphaL n)) ^ 2 +
          (alphaL n) ^ 2 * (expectedSolutionSq μ K Rtikh fTrue η n (alphaL n)) ^ 2)
        (3 / 2 : ℝ) := rfl

/-- The leading normalized term of the expected L-curve curvature, evaluated
at each parameter `alphaL n` from the residual and solution energies. -/
@[expose] def expectedCurvatureLeadingNormalizedAlong : ℕ → ℝ :=
  fun n ↦
    LCurve.leadingEnergyCurvatureTerm
      (expectedResidualSq μ K Rtikh fTrue η n)
      (expectedSolutionSq μ K Rtikh fTrue η n) (alphaL n)

omit [CompleteSpace H] [CompleteSpace F] [MeasureTheory.IsProbabilityMeasure μ] in
/-- At index `n`, the leading normalized term is the energy product times the
weighted sum of the energies, divided by the common curvature denominator. -/
theorem expectedCurvatureLeadingNormalizedAlong_apply (n : ℕ) :
    expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n =
      (expectedResidualSq μ K Rtikh fTrue η n (alphaL n) *
          expectedSolutionSq μ K Rtikh fTrue η n (alphaL n) *
          (alphaL n * expectedResidualSq μ K Rtikh fTrue η n (alphaL n) +
            (alphaL n) ^ 2 * expectedSolutionSq μ K Rtikh fTrue η n (alphaL n))) /
        expectedCurvatureDenominatorAlong μ K Rtikh fTrue η alphaL n := rfl

/-- The derivative-dependent normalized term of the expected L-curve curvature,
evaluated at each parameter `alphaL n` using the solution-energy derivative. -/
@[expose] def expectedCurvatureDerivativeNormalizedAlong : ℕ → ℝ :=
  fun n ↦
    LCurve.derivativeEnergyCurvatureTerm
      (expectedResidualSq μ K Rtikh fTrue η n)
      (expectedSolutionSq μ K Rtikh fTrue η n) (alphaL n)

omit [CompleteSpace H] [CompleteSpace F] [MeasureTheory.IsProbabilityMeasure μ] in
/-- At index `n`, the derivative-dependent term divides the squared energy product
by the solution-energy derivative and then by the common curvature denominator. -/
theorem expectedCurvatureDerivativeNormalizedAlong_apply (n : ℕ) :
    expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n =
      (((expectedResidualSq μ K Rtikh fTrue η n (alphaL n) *
            expectedSolutionSq μ K Rtikh fTrue η n (alphaL n)) ^ 2) /
          deriv (expectedSolutionSq μ K Rtikh fTrue η n) (alphaL n)) /
        expectedCurvatureDenominatorAlong μ K Rtikh fTrue η alphaL n := rfl

omit [CompleteSpace H] [CompleteSpace F] [MeasureTheory.IsProbabilityMeasure μ] in
/-- Along any parameter sequence `alphaL`, the signed expected curvature is
the negative of the sum of its leading and derivative-dependent normalized terms. -/
theorem expectedCurvatureAlong_eq_neg_add :
    (fun n ↦ expectedCurvature μ K Rtikh fTrue η n (alphaL n)) =
      fun n ↦
        -(expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n +
          expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n) := by
  funext n
  rw [expectedCurvature_apply]
  exact LCurve.curvatureFromEnergies_eq_neg_add
    (expectedResidualSq μ K Rtikh fTrue η n) (expectedSolutionSq μ K Rtikh fTrue η n) (alphaL n)

end

/-- Scalar profiles for the two normalized terms of the expected Tikhonov L-curve
curvature along `alphaL`. Both sequences `u` and `z` tend to zero. At index
`n`, the leading and derivative-dependent terms have numerators
`u n * (1 + u n)` and `z n`, respectively, over the common denominator
`(1 + u n ^ 2)^(3/2)`. -/
structure NormalizedCurvatureProfile (alphaL : ℕ → ℝ) where
  u : ℕ → ℝ
  z : ℕ → ℝ
  leading_profile :
    ∀ n,
      expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n =
        u n * (1 + u n) / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ)
  derivative_profile :
    ∀ n,
      expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n =
        z n / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ)
  hu : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ))
  hz : Filter.Tendsto z Filter.atTop (nhds (0 : ℝ))

namespace NormalizedCurvatureProfile

variable {μ K Rtikh fTrue η} {alphaL : ℕ → ℝ}

/-- Construct a normalized expected curvature profile from scalar sequences `u` and `z`
that tend to zero and identify the leading and derivative-dependent curvature sequences
along `alphaL` with their respective scalar formulas. -/
def ofProfiles (u z : ℕ → ℝ)
    (hLeading :
      (fun n ↦ LCurve.leadingEnergyCurvatureTerm
        (expectedResidualSq μ K Rtikh fTrue η n)
        (expectedSolutionSq μ K Rtikh fTrue η n) (alphaL n)) =
        (fun n ↦ u n * (1 + u n) / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ)))
    (hDerivative :
      (fun n ↦ LCurve.derivativeEnergyCurvatureTerm
        (expectedResidualSq μ K Rtikh fTrue η n)
        (expectedSolutionSq μ K Rtikh fTrue η n) (alphaL n)) =
        (fun n ↦ z n / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ)))
    (hu : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ)))
    (hz : Filter.Tendsto z Filter.atTop (nhds (0 : ℝ))) :
    NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL :=
  ⟨u, z, fun n ↦ congrFun hLeading n, fun n ↦ congrFun hDerivative n, hu, hz⟩

/-- The signed scalar profile is the negative of the sum of the two normalized
scalar terms at each index. -/
@[expose] def signedProfile (profile : NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL) :
    ℕ → ℝ :=
  fun n ↦
    -(profile.u n * (1 + profile.u n) / Real.rpow (1 + profile.u n ^ 2) (3 / 2 : ℝ) +
      profile.z n / Real.rpow (1 + profile.u n ^ 2) (3 / 2 : ℝ))

/-- The expected L-curve curvature at parameter `alphaL n` equals the signed
scalar profile at index `n`. -/
theorem expectedCurvature_eq_signedProfile
    (profile : NormalizedCurvatureProfile μ K Rtikh fTrue η alphaL) (n : ℕ) :
    expectedCurvature μ K Rtikh fTrue η n (alphaL n) = profile.signedProfile n := by
  rw [expectedCurvature_apply, LCurve.curvatureFromEnergies_eq_neg_add]
  change
    -(expectedCurvatureLeadingNormalizedAlong μ K Rtikh fTrue η alphaL n +
      expectedCurvatureDerivativeNormalizedAlong μ K Rtikh fTrue η alphaL n) =
      profile.signedProfile n
  rw [profile.leading_profile n, profile.derivative_profile n, signedProfile]

end NormalizedCurvatureProfile

omit [CompleteSpace H] [CompleteSpace F] [MeasureTheory.IsProbabilityMeasure μ] in
/-- A family minimizes negated expected curvature over positive competitors exactly when,
at each index, its expected curvature is at least that of every positive parameter.
The comparison allows the chosen parameter to lie outside the competitor set. -/
theorem cornerFamily_iff (alphaL : ℕ → ℝ) :
    ParameterChoice.IsOptimalParameterFamily
        (fun n α ↦ -(expectedCurvature μ K Rtikh fTrue η n α))
        (fun _ ↦ Set.Ioi (0 : ℝ)) alphaL ↔
      ∀ n, LCurve.IsCornerParameter (expectedCurvature μ K Rtikh fTrue η n) (alphaL n) := by
  constructor
  · intro h_corner n
    -- Rewrite the optimal-family owner to the pointwise minimizer relation.
    rw [ParameterChoice.isOptimalParameterFamily_iff] at h_corner
    rw [LCurve.IsCornerParameter_iff, isMaxOn_iff]
    intro β hβ
    -- Convert minimizing `-κ` into maximizing `κ` by negating the comparison.
    exact neg_le_neg_iff.mp ((isMinOn_iff.mp (h_corner n)) β hβ)
  · intro h_corner
    -- Repackage the pointwise corner maximizers as the optimal family for `-κ`.
    rw [ParameterChoice.isOptimalParameterFamily_iff]
    intro n
    rw [isMinOn_iff]
    intro β hβ
    -- Negating the pointwise maximality inequality gives the minimizer inequality.
    exact
      neg_le_neg_iff.mpr
        ((isMaxOn_iff.mp ((LCurve.IsCornerParameter_iff _ _).mp (h_corner n))) β hβ)

end

end TikhonovExpectedCurve
