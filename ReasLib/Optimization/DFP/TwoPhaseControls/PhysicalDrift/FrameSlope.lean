/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/RawFrameSlopeCoefficientBridge.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.AmplitudeSecondJet.Converse

/-!
# Quadratic germ of the relative-frame slope

The ratio of the lower-left and upper-left entries of the product frame
has a quadratic germ determined by the four input entry germs. Its linear
coefficient is `-3` when the two off-diagonal linear coefficients sum to
three. Twice continuously differentiable entries give a twice
continuously differentiable slope at zero when the denominator is
nonzero there.
-/

public section

noncomputable section

namespace DFP.TwoLeg.Mixed

/-- Quadratic germs of the four frame entries determine the quadratic germ of the
lower-left/upper-left relative-frame quotient. If the off-diagonal linear
coefficients sum to `3`, the quotient has linear coefficient `-3`. -/
theorem rawFrameSlope_quadraticGerm
    {E₁ X₁ E₂ X₂ : ℝ → ℝ}
    {e₁ e₁₂ x₁ x₁₂ e₂ e₂₂ x₂ x₂₂ : ℝ}
    (hE₁ : HasQuadraticGerm E₁ 0 e₁ e₁₂)
    (hX₁ : HasQuadraticGerm X₁ 1 x₁ x₁₂)
    (hE₂ : HasQuadraticGerm E₂ 0 e₂ e₂₂)
    (hX₂ : HasQuadraticGerm X₂ 1 x₂ x₂₂)
    (hlinear : e₁ + e₂ = 3) :
    HasQuadraticGerm
      (fun r ↦ -(E₁ r * X₂ r + X₁ r * E₂ r) /
        (X₁ r * X₂ r - E₁ r * E₂ r))
      0 (-3)
      (-(e₁ * x₂ + e₁₂ + e₂₂ + x₁ * e₂) +
        (e₁ + e₂) * (x₁ + x₂)) := by
  let numerator : ℝ → ℝ := fun r ↦
    -(E₁ r * X₂ r + X₁ r * E₂ r)
  let denominator : ℝ → ℝ := fun r ↦
    X₁ r * X₂ r - E₁ r * E₂ r
  have hfirstProduct := hE₁.mul hX₂
  have hsecondProduct := hX₁.mul hE₂
  have hsum := hfirstProduct.add hsecondProduct
  have hnumeratorRaw := hsum.neg
  have hnumeratorCoeff : HasQuadraticGerm
      (fun r ↦ -(E₁ r * X₂ r + X₁ r * E₂ r)) 0 (-(e₁ + e₂))
      (-(e₁ * x₂ + e₁₂ + e₂₂ + x₁ * e₂)) := by
    apply hnumeratorRaw.congrCoefficients
    · ring
    · ring
    · ring
  have hnumerator : HasQuadraticGerm numerator 0 (-(e₁ + e₂))
      (-(e₁ * x₂ + e₁₂ + e₂₂ + x₁ * e₂)) := by
    apply hnumeratorCoeff.congrFunction
    intro r
    rfl
  have hdenominatorRaw := (hX₁.mul hX₂).sub (hE₁.mul hE₂)
  have hdenominatorCoeff : HasQuadraticGerm
      (fun r ↦ X₁ r * X₂ r - E₁ r * E₂ r) 1 (x₁ + x₂)
      (x₁ * x₂ + x₁₂ + x₂₂ - e₁ * e₂) := by
    apply hdenominatorRaw.congrCoefficients
    · ring
    · ring
    · ring
  have hdenominator : HasQuadraticGerm denominator 1 (x₁ + x₂)
      (x₁ * x₂ + x₁₂ + x₂₂ - e₁ * e₂) := by
    apply hdenominatorCoeff.congrFunction
    intro r
    rfl
  have hdenominatorBase : (1 : ℝ) ≠ 0 := by
    norm_num
  have hquotientRaw := hnumerator.div hdenominator
    hdenominatorBase
  have hquotientCoeff : HasQuadraticGerm
      (fun r ↦ numerator r / denominator r) 0 (-3)
      (-(e₁ * x₂ + e₁₂ + e₂₂ + x₁ * e₂) +
        (e₁ + e₂) * (x₁ + x₂)) := by
    apply hquotientRaw.congrCoefficients
    · ring
    · rw [hlinear]
      ring
    · ring
  apply hquotientCoeff.congrFunction
  intro r
  rfl

/-- The signed relative-frame slope quotient of four paths that are `C²` at zero
is `C²` there when its denominator is nonzero at zero. -/
theorem rawFrameSlope_contDiffAt
    {E₁ X₁ E₂ X₂ : ℝ → ℝ}
    (hE₁ : ContDiffAt ℝ 2 E₁ 0)
    (hX₁ : ContDiffAt ℝ 2 X₁ 0)
    (hE₂ : ContDiffAt ℝ 2 E₂ 0)
    (hX₂ : ContDiffAt ℝ 2 X₂ 0)
    (hden : X₁ 0 * X₂ 0 - E₁ 0 * E₂ 0 ≠ 0) :
    ContDiffAt ℝ 2
      (fun r ↦ -(E₁ r * X₂ r + X₁ r * E₂ r) /
        (X₁ r * X₂ r - E₁ r * E₂ r)) 0 := by
  have hnumerator : ContDiffAt ℝ 2
      (fun r ↦ -(E₁ r * X₂ r + X₁ r * E₂ r)) 0 := by
    exact (hE₁.mul hX₂).add (hX₁.mul hE₂) |>.neg
  have hdenominator : ContDiffAt ℝ 2
      (fun r ↦ X₁ r * X₂ r - E₁ r * E₂ r) 0 := by
    exact (hX₁.mul hX₂).sub (hE₁.mul hE₂)
  exact hnumerator.div hdenominator hden

/-- The signed relative-frame slope quotient is `C²` at zero and has derivative
`-3` there when its denominator is nonzero at zero and the four `C²` entry paths
have the specified quadratic germs with off-diagonal linear coefficients summing to `3`. -/
theorem rawFrameSlope_contDiffAt_and_deriv
    {E₁ X₁ E₂ X₂ : ℝ → ℝ}
    {e₁ e₁₂ x₁ x₁₂ e₂ e₂₂ x₂ x₂₂ : ℝ}
    (hE₁Regular : ContDiffAt ℝ 2 E₁ 0)
    (hX₁Regular : ContDiffAt ℝ 2 X₁ 0)
    (hE₂Regular : ContDiffAt ℝ 2 E₂ 0)
    (hX₂Regular : ContDiffAt ℝ 2 X₂ 0)
    (hE₁ : HasQuadraticGerm E₁ 0 e₁ e₁₂)
    (hX₁ : HasQuadraticGerm X₁ 1 x₁ x₁₂)
    (hE₂ : HasQuadraticGerm E₂ 0 e₂ e₂₂)
    (hX₂ : HasQuadraticGerm X₂ 1 x₂ x₂₂)
    (hden : X₁ 0 * X₂ 0 - E₁ 0 * E₂ 0 ≠ 0)
    (hlinear : e₁ + e₂ = 3) :
    ContDiffAt ℝ 2
        (fun r ↦ -(E₁ r * X₂ r + X₁ r * E₂ r) /
          (X₁ r * X₂ r - E₁ r * E₂ r)) 0 ∧
      deriv (fun r ↦ -(E₁ r * X₂ r + X₁ r * E₂ r) /
        (X₁ r * X₂ r - E₁ r * E₂ r)) 0 = -3 := by
  have hregular := rawFrameSlope_contDiffAt
    hE₁Regular hX₁Regular hE₂Regular hX₂Regular hden
  have hgerm := rawFrameSlope_quadraticGerm
    hE₁ hX₁ hE₂ hX₂ hlinear
  have hderiv := hgerm.deriv_eq_linear_of_contDiffAt hregular
  exact ⟨hregular, hderiv⟩

end DFP.TwoLeg.Mixed
