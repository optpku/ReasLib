/-
Source: https://github.com/imathwy/DFP_wolfe_local
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawCenterFrame
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterControlScale
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.AmplitudeSecondJet.Converse
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusJetCertificates
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusFrameQuadraticGerm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/WeightedCenterBracketGerm.lean
-/

public section

noncomputable section

open scoped EuclideanSpace Matrix

namespace DFP.TwoLeg.Mixed

namespace WeightedCenterBracket

/-! The normal forms express the two normalized displacements as scalar paths.
Pointwise identities connect these paths to the vector-valued center bracket. -/

/-- The first-leg normalized displacement coordinate at index `1`. -/
@[expose]
def firstDisplacementCoordinate
    (b : ℝ) (p : ℝ → ℝ) : ℝ → ℝ :=
  fun r ↦ -(2 / 3 : ℝ) * (p r + 1) / (1 + 2 * b * r + r ^ 2)

/-- The first-leg normalized displacement coordinate at index `0`. -/
@[expose]
def firstDisplacementTransverse
    (b : ℝ) (p : ℝ → ℝ) : ℝ → ℝ :=
  fun r ↦ r * firstDisplacementCoordinate b p r

/-- The denominator of the second-leg normalized displacement. -/
@[expose]
def secondDisplacementDenominator
    (b : ℝ) (L H Q U : ℝ → ℝ) : ℝ → ℝ :=
  fun r ↦
    r * L r * Q r * (r * L r * Q r - 2 * b * H r * U r) +
      H r * U r * (H r * U r - 2 * b * r * L r * Q r)

/-- The common numerator of the two second-leg normalized
displacement coordinates. -/
@[expose]
def secondDisplacementNumerator
    (L H Q U : ℝ → ℝ) : ℝ → ℝ :=
  fun r ↦ L r * Q r ^ 2 + H r * U r ^ 2

/-- The common scalar multiplying the canonical second-leg
displacement direction. -/
@[expose]
def secondDisplacementScale
    (b : ℝ) (L H Q U : ℝ → ℝ) : ℝ → ℝ :=
  fun r ↦ -(1 / 3 : ℝ) * secondDisplacementNumerator L H Q U r /
    secondDisplacementDenominator b L H Q U r

/-- The linear coefficient of the second-leg common scale
in terms of the four component germs. -/
@[expose]
def secondDisplacementScaleLinear
    (b l₁ h₁ q₁ u₁ : ℝ) : ℝ :=
  -((h₁ + l₁ + 4 * q₁ + 2 * u₁) -
      3 * (2 * (-4 * b + h₁ + u₁))) / 3

/-- The quadratic coefficient of the second-leg common scale
in terms of the four component germs. -/
@[expose]
def secondDisplacementScaleQuadratic
    (b l₁ l₂ h₁ h₂ q₁ q₂ u₁ u₂ : ℝ) : ℝ :=
  -((2 * h₁ * u₁ + h₂ + 2 * l₁ * q₁ + l₂ + 2 * q₁ ^ 2 +
        4 * q₂ + u₁ ^ 2 + 2 * u₂) -
      (h₁ + l₁ + 4 * q₁ + 2 * u₁) * (2 * (-4 * b + h₁ + u₁)) +
      3 * ((2 * (-4 * b + h₁ + u₁)) ^ 2 -
        (-8 * b * h₁ - 4 * b * l₁ - 8 * b * q₁ - 8 * b * u₁ +
          h₁ ^ 2 + 4 * h₁ * u₁ + 2 * h₂ + u₁ ^ 2 + 2 * u₂ + 4))) / 3

/-- The second-leg normalized displacement coordinate at index `0`. -/
@[expose]
def secondDisplacementTransverse
    (b : ℝ) (L H Q U : ℝ → ℝ) : ℝ → ℝ :=
  fun r ↦ secondDisplacementScale b L H Q U r * (r * L r * Q r)

/-- The second-leg normalized displacement coordinate at index `1`. -/
@[expose]
def secondDisplacementCoordinate
    (b : ℝ) (L H Q U : ℝ → ℝ) : ℝ → ℝ :=
  fun r ↦ secondDisplacementScale b L H Q U r * (H r * U r)

/-- The raw first normalized displacement is the pair of the
transverse and coordinate scalar paths. -/
theorem firstNormalizedDisplacement_coordinatePair
    (b r : ℝ) (p : ℝ → ℝ) :
    CenterRaw.firstNormalizedDisplacement b r (p r) =
      ![firstDisplacementTransverse b p r, firstDisplacementCoordinate b p r] := by
  ext i
  fin_cases i
  · change
      (-(2 / 3 : ℝ) * (p r + 1) / (1 + 2 * b * r + r ^ 2)) * r =
        r * (-(2 / 3 : ℝ) * (p r + 1) / (1 + 2 * b * r + r ^ 2))
    ring
  · simp [CenterRaw.firstNormalizedDisplacement, firstDisplacementTransverse,
      firstDisplacementCoordinate]

/-- The raw second normalized displacement is the pair of the
transverse and coordinate scalar paths. -/
theorem secondNormalizedDisplacement_coordinatePair
    (b r : ℝ) (L H Q U : ℝ → ℝ) :
    CenterRaw.secondNormalizedDisplacement b r (L r) (H r) (Q r) (U r) =
      ![secondDisplacementTransverse b L H Q U r,
        secondDisplacementCoordinate b L H Q U r] := by
  ext i
  fin_cases i
  · simp [CenterRaw.secondNormalizedDisplacement, secondDisplacementTransverse,
      secondDisplacementCoordinate, secondDisplacementScale,
      secondDisplacementNumerator, secondDisplacementDenominator]
  · simp [CenterRaw.secondNormalizedDisplacement, secondDisplacementTransverse,
      secondDisplacementCoordinate, secondDisplacementScale,
      secondDisplacementNumerator, secondDisplacementDenominator]

/-- A quadratic germ for the input scalar produces both
first-leg normalized displacement coordinate germs. -/
theorem firstDisplacement_quadraticGerms
    {b : ℝ} {p : ℝ → ℝ} {p₁ p₂ : ℝ}
    (hp : HasQuadraticGerm p 2 p₁ p₂) :
    HasQuadraticGerm (firstDisplacementCoordinate b p) (-2)
        (4 * b - (2 / 3 : ℝ) * p₁)
        (2 - 8 * b ^ 2 + (4 / 3 : ℝ) * b * p₁ - (2 / 3 : ℝ) * p₂) ∧
      HasQuadraticGerm (firstDisplacementTransverse b p) 0 (-2)
        (4 * b - (2 / 3 : ℝ) * p₁) := by
  have hden : HasQuadraticGerm
      (fun r : ℝ ↦ 1 + 2 * b * r + r ^ 2) 1 (2 * b) 1 := by
    apply (HasQuadraticGerm.model 1 (2 * b) 1).congrFunction
    intro r
    simp only [quadraticModel]
    ring
  have hnum := hp.add (HasQuadraticGerm.model 1 0 0)
  have hquot := hnum.div hden one_ne_zero
  have hscaled := hquot.constMul (-(2 / 3 : ℝ))
  have hcoordinate : HasQuadraticGerm
      (firstDisplacementCoordinate b p) (-2)
        (4 * b - (2 / 3 : ℝ) * p₁)
        (2 - 8 * b ^ 2 + (4 / 3 : ℝ) * b * p₁ - (2 / 3 : ℝ) * p₂) := by
    have hconstant : (-(2 / 3 : ℝ)) * ((2 + 1) * 1⁻¹) = -2 := by
      ring
    have hlinear :
        (-(2 / 3 : ℝ)) * ((2 + 1) * (-(2 * b) / 1 ^ 2) +
          (p₁ + 0) * 1⁻¹) = 4 * b - (2 / 3 : ℝ) * p₁ := by
      ring
    have hquadratic :
        (-(2 / 3 : ℝ)) *
            ((2 + 1) * ((2 * b) ^ 2 / 1 ^ 3 - 1 / 1 ^ 2) +
              (p₁ + 0) * (-(2 * b) / 1 ^ 2) +
              (p₂ + 0) * 1⁻¹) =
          2 - 8 * b ^ 2 + (4 / 3 : ℝ) * b * p₁ - (2 / 3 : ℝ) * p₂ := by
      ring
    have hcoeff := hscaled.congrCoefficients hconstant hlinear hquadratic
    apply hcoeff.congrFunction
    intro r
    simp only [firstDisplacementCoordinate, quadraticModel, zero_mul, add_zero]
    ring
  have hradius : HasQuadraticGerm (fun r : ℝ ↦ r) 0 1 0 := by
    apply (HasQuadraticGerm.model 0 1 0).congrFunction
    intro r
    simp only [quadraticModel]
    ring
  have htransRaw := hradius.mul hcoordinate
  have htransConstant : (0 : ℝ) * (-2) = 0 := by
    ring
  have htransLinear : 0 * (4 * b - (2 / 3 : ℝ) * p₁) + 1 * (-2) = -2 := by
    ring
  have htransQuadratic :
      0 * (2 - 8 * b ^ 2 + (4 / 3 : ℝ) * b * p₁ - (2 / 3 : ℝ) * p₂) +
          1 * (4 * b - (2 / 3 : ℝ) * p₁) + 0 * (-2) =
        4 * b - (2 / 3 : ℝ) * p₁ := by
    ring
  have htransCoeff := htransRaw.congrCoefficients
    htransConstant htransLinear htransQuadratic
  have htrans : HasQuadraticGerm (firstDisplacementTransverse b p) 0 (-2)
      (4 * b - (2 / 3 : ℝ) * p₁) := by
    apply htransCoeff.congrFunction
    intro r
    simp only [firstDisplacementTransverse]
  exact ⟨hcoordinate, htrans⟩

/-- A numerator germ at `3` and a denominator germ at `1`
determine the quadratic germ of the normalized second-leg scale. -/
theorem secondDisplacementScale_quadraticGerm_of_factorGerms
    {N D : ℝ → ℝ} {n₁ n₂ d₁ d₂ : ℝ}
    (hN : HasQuadraticGerm N 3 n₁ n₂)
    (hD : HasQuadraticGerm D 1 d₁ d₂) :
    HasQuadraticGerm (fun r ↦ -(1 / 3 : ℝ) * N r / D r) (-1)
      (-(n₁ - 3 * d₁) / 3)
      (-(3 * (d₁ ^ 2 - d₂) - n₁ * d₁ + n₂) / 3) := by
  have hquot := hN.div hD one_ne_zero
  have hscaled := hquot.constMul (-(1 / 3 : ℝ))
  have hconstant : (-(1 / 3 : ℝ)) * (3 * 1⁻¹) = -1 := by
    ring
  have hlinear :
      (-(1 / 3 : ℝ)) * (3 * (-(d₁) / 1 ^ 2) + n₁ * 1⁻¹) =
        -(n₁ - 3 * d₁) / 3 := by
    ring
  have hquadratic :
      (-(1 / 3 : ℝ)) *
          (3 * (d₁ ^ 2 / 1 ^ 3 - d₂ / 1 ^ 2) +
            n₁ * (-(d₁) / 1 ^ 2) + n₂ * 1⁻¹) =
        -(3 * (d₁ ^ 2 - d₂) - n₁ * d₁ + n₂) / 3 := by
    ring
  have hcoeff := hscaled.congrCoefficients hconstant hlinear hquadratic
  apply hcoeff.congrFunction
  intro r
  rw [div_eq_mul_inv]
  ring

/-- The factor-germ scale adapter specializes to the named
second-leg displacement scale without exposing its quotient implementation. -/
theorem secondDisplacementScale_quadraticGerm
    {b : ℝ} {L H Q U : ℝ → ℝ} {n₁ n₂ d₁ d₂ : ℝ}
    (hN : HasQuadraticGerm (secondDisplacementNumerator L H Q U) 3 n₁ n₂)
    (hD : HasQuadraticGerm (secondDisplacementDenominator b L H Q U) 1 d₁ d₂) :
    HasQuadraticGerm (secondDisplacementScale b L H Q U) (-1)
      (-(n₁ - 3 * d₁) / 3)
      (-(3 * (d₁ ^ 2 - d₂) - n₁ * d₁ + n₂) / 3) := by
  have hscale := secondDisplacementScale_quadraticGerm_of_factorGerms hN hD
  apply hscale.congrFunction
  intro r
  simp only [secondDisplacementScale, secondDisplacementNumerator,
    secondDisplacementDenominator]

/-- The four factor germs determine the numerator germ of
the second-leg normalized displacement scale. -/
theorem secondDisplacementNumerator_quadraticGerm
    {L H Q U : ℝ → ℝ} {l₁ l₂ h₁ h₂ q₁ q₂ u₁ u₂ : ℝ}
    (hL : HasQuadraticGerm L 2 l₁ l₂)
    (hH : HasQuadraticGerm H 1 h₁ h₂)
    (hQ : HasQuadraticGerm Q 1 q₁ q₂)
    (hU : HasQuadraticGerm U 1 u₁ u₂) :
    HasQuadraticGerm (secondDisplacementNumerator L H Q U) 3
      (h₁ + l₁ + 4 * q₁ + 2 * u₁)
      (2 * h₁ * u₁ + h₂ + 2 * l₁ * q₁ + l₂ + 2 * q₁ ^ 2 +
        4 * q₂ + u₁ ^ 2 + 2 * u₂) := by
  have hQSquareRaw := hQ.mul hQ
  have hQSquare : HasQuadraticGerm (fun r ↦ Q r ^ 2) 1 (2 * q₁)
      (q₁ ^ 2 + 2 * q₂) := by
    have hcoeff : HasQuadraticGerm (fun r ↦ Q r * Q r) 1 (2 * q₁)
        (q₁ ^ 2 + 2 * q₂) := by
      apply hQSquareRaw.congrCoefficients
      · ring
      · ring
      · ring
    apply hcoeff.congrFunction
    intro r
    ring
  have hUSquareRaw := hU.mul hU
  have hUSquare : HasQuadraticGerm (fun r ↦ U r ^ 2) 1 (2 * u₁)
      (u₁ ^ 2 + 2 * u₂) := by
    have hcoeff : HasQuadraticGerm (fun r ↦ U r * U r) 1 (2 * u₁)
        (u₁ ^ 2 + 2 * u₂) := by
      apply hUSquareRaw.congrCoefficients
      · ring
      · ring
      · ring
    apply hcoeff.congrFunction
    intro r
    ring
  have hLQSquareRaw := hL.mul hQSquare
  have hLQSquare : HasQuadraticGerm (fun r ↦ L r * Q r ^ 2) 2
      (l₁ + 4 * q₁)
      (2 * l₁ * q₁ + l₂ + 2 * q₁ ^ 2 + 4 * q₂) := by
    have hcoeff : HasQuadraticGerm (fun r ↦ L r * Q r ^ 2) 2
        (l₁ + 4 * q₁)
        (2 * l₁ * q₁ + l₂ + 2 * q₁ ^ 2 + 4 * q₂) := by
      apply hLQSquareRaw.congrCoefficients
      · ring
      · ring
      · ring
    exact hcoeff
  have hHUSquareRaw := hH.mul hUSquare
  have hHUSquare : HasQuadraticGerm (fun r ↦ H r * U r ^ 2) 1
      (h₁ + 2 * u₁) (2 * h₁ * u₁ + h₂ + u₁ ^ 2 + 2 * u₂) := by
    have hcoeff : HasQuadraticGerm (fun r ↦ H r * U r ^ 2) 1
        (h₁ + 2 * u₁) (2 * h₁ * u₁ + h₂ + u₁ ^ 2 + 2 * u₂) := by
      apply hHUSquareRaw.congrCoefficients
      · ring
      · ring
      · ring
    exact hcoeff
  have hsumRaw := hLQSquare.add hHUSquare
  have hsum : HasQuadraticGerm
      (fun r ↦ L r * Q r ^ 2 + H r * U r ^ 2) 3
      (h₁ + l₁ + 4 * q₁ + 2 * u₁)
      (2 * h₁ * u₁ + h₂ + 2 * l₁ * q₁ + l₂ + 2 * q₁ ^ 2 +
        4 * q₂ + u₁ ^ 2 + 2 * u₂) := by
    have hcoeff : HasQuadraticGerm
        (fun r ↦ L r * Q r ^ 2 + H r * U r ^ 2) 3
        (h₁ + l₁ + 4 * q₁ + 2 * u₁)
        (2 * h₁ * u₁ + h₂ + 2 * l₁ * q₁ + l₂ + 2 * q₁ ^ 2 +
          4 * q₂ + u₁ ^ 2 + 2 * u₂) := by
      apply hsumRaw.congrCoefficients
      · ring
      · ring
      · ring
    exact hcoeff
  apply hsum.congrFunction
  intro r
  rfl

/-- The four factor germs determine the denominator germ
of the second-leg normalized displacement scale. -/
theorem secondDisplacementDenominator_quadraticGerm
    {b : ℝ} {L H Q U : ℝ → ℝ} {l₁ l₂ h₁ h₂ q₁ q₂ u₁ u₂ : ℝ}
    (hL : HasQuadraticGerm L 2 l₁ l₂)
    (hH : HasQuadraticGerm H 1 h₁ h₂)
    (hQ : HasQuadraticGerm Q 1 q₁ q₂)
    (hU : HasQuadraticGerm U 1 u₁ u₂) :
    HasQuadraticGerm (secondDisplacementDenominator b L H Q U) 1
      (2 * (-4 * b + h₁ + u₁))
      (-8 * b * h₁ - 4 * b * l₁ - 8 * b * q₁ - 8 * b * u₁ +
        h₁ ^ 2 + 4 * h₁ * u₁ + 2 * h₂ + u₁ ^ 2 + 2 * u₂ + 4) := by
  have hLQRaw := hL.mul hQ
  have hLQ : HasQuadraticGerm (fun r ↦ L r * Q r) 2
      (2 * q₁ + l₁) (2 * q₂ + l₁ * q₁ + l₂) := by
    have hcoeff : HasQuadraticGerm (fun r ↦ L r * Q r) 2
        (2 * q₁ + l₁) (2 * q₂ + l₁ * q₁ + l₂) := by
      apply hLQRaw.congrCoefficients
      · ring
      · ring
      · ring
    exact hcoeff
  have hradius : HasQuadraticGerm (fun r : ℝ ↦ r) 0 1 0 := by
    apply (HasQuadraticGerm.model 0 1 0).congrFunction
    intro r
    simp only [quadraticModel]
    ring
  have hXRaw := hradius.mul hLQ
  have hX : HasQuadraticGerm (fun r ↦ r * L r * Q r) 0 2
      (l₁ + 2 * q₁) := by
    have hconstant : (0 : ℝ) * 2 = 0 := by ring
    have hlinear : 0 * (2 * q₁ + l₁) + 1 * 2 = 2 := by ring
    have hquadratic :
        0 * (2 * q₂ + l₁ * q₁ + l₂) + 1 * (2 * q₁ + l₁) + 0 * 2 =
          l₁ + 2 * q₁ := by ring
    have hcoeff : HasQuadraticGerm (fun r ↦ r * (L r * Q r)) 0 2
        (l₁ + 2 * q₁) := by
      exact hXRaw.congrCoefficients hconstant hlinear hquadratic
    apply hcoeff.congrFunction
    intro r
    ring
  have hHURaw := hH.mul hU
  have hHU : HasQuadraticGerm (fun r ↦ H r * U r) 1
      (h₁ + u₁) (h₂ + h₁ * u₁ + u₂) := by
    have hcoeff : HasQuadraticGerm (fun r ↦ H r * U r) 1
        (h₁ + u₁) (h₂ + h₁ * u₁ + u₂) := by
      apply hHURaw.congrCoefficients
      · ring
      · ring
      · ring
    exact hcoeff
  have hleftRaw := hX.sub (hHU.constMul (2 * b))
  have hleft : HasQuadraticGerm
      (fun r ↦ r * L r * Q r - 2 * b * (H r * U r)) (-2 * b)
      (2 - 2 * b * (h₁ + u₁))
      (l₁ + 2 * q₁ - 2 * b * (h₂ + h₁ * u₁ + u₂)) := by
    have hcoeff : HasQuadraticGerm
        (fun r ↦ r * L r * Q r - 2 * b * (H r * U r)) (-2 * b)
        (2 - 2 * b * (h₁ + u₁))
        (l₁ + 2 * q₁ - 2 * b * (h₂ + h₁ * u₁ + u₂)) := by
      apply hleftRaw.congrCoefficients
      · ring
      · ring
      · ring
    apply hcoeff.congrFunction
    intro r
    ring
  have hrightRaw := hHU.sub (hX.constMul (2 * b))
  have hright : HasQuadraticGerm
      (fun r ↦ H r * U r - 2 * b * (r * L r * Q r)) 1
      (h₁ + u₁ - 4 * b)
      (h₂ + h₁ * u₁ + u₂ - 2 * b * (l₁ + 2 * q₁)) := by
    have hcoeff : HasQuadraticGerm
        (fun r ↦ H r * U r - 2 * b * (r * L r * Q r)) 1
        (h₁ + u₁ - 4 * b)
        (h₂ + h₁ * u₁ + u₂ - 2 * b * (l₁ + 2 * q₁)) := by
      apply hrightRaw.congrCoefficients
      · ring
      · ring
      · ring
    apply hcoeff.congrFunction
    intro r
    ring
  have hsumRaw := hX.mul hleft |>.add (hHU.mul hright)
  have hsum : HasQuadraticGerm
      (fun r ↦
        (r * L r * Q r) * (r * L r * Q r - 2 * b * (H r * U r)) +
          (H r * U r) * (H r * U r - 2 * b * (r * L r * Q r))) 1
      (2 * (-4 * b + h₁ + u₁))
      (-8 * b * h₁ - 4 * b * l₁ - 8 * b * q₁ - 8 * b * u₁ +
        h₁ ^ 2 + 4 * h₁ * u₁ + 2 * h₂ + u₁ ^ 2 + 2 * u₂ + 4) := by
    have hcoeff : HasQuadraticGerm
        (fun r ↦
          (r * L r * Q r) * (r * L r * Q r - 2 * b * (H r * U r)) +
            (H r * U r) * (H r * U r - 2 * b * (r * L r * Q r))) 1
        (2 * (-4 * b + h₁ + u₁))
        (-8 * b * h₁ - 4 * b * l₁ - 8 * b * q₁ - 8 * b * u₁ +
          h₁ ^ 2 + 4 * h₁ * u₁ + 2 * h₂ + u₁ ^ 2 + 2 * u₂ + 4) := by
      apply hsumRaw.congrCoefficients
      · ring
      · ring
      · ring
    exact hcoeff
  apply hsum.congrFunction
  intro r
  simp only [secondDisplacementDenominator]
  ring

/-- A scale germ and the four factor germs determine both
second-leg normalized displacement coordinate germs. -/
theorem secondDisplacementCoordinates_quadraticGerms_of_scaleGerm
    {S L H Q U : ℝ → ℝ}
    {s₁ s₂ l₁ l₂ h₁ h₂ q₁ q₂ u₁ u₂ : ℝ}
    (hS : HasQuadraticGerm S (-1) s₁ s₂)
    (hL : HasQuadraticGerm L 2 l₁ l₂)
    (hH : HasQuadraticGerm H 1 h₁ h₂)
    (hQ : HasQuadraticGerm Q 1 q₁ q₂)
    (hU : HasQuadraticGerm U 1 u₁ u₂) :
    HasQuadraticGerm (fun r ↦ S r * (r * L r * Q r)) 0 (-2)
        (-(l₁ + 2 * q₁) + 2 * s₁) ∧
      HasQuadraticGerm (fun r ↦ S r * (H r * U r)) (-1)
        (s₁ - h₁ - u₁)
        (s₂ - h₂ - h₁ * u₁ - u₂ + s₁ * (h₁ + u₁)) := by
  have hLQ := hL.mul hQ
  have hradius : HasQuadraticGerm (fun r : ℝ ↦ r) 0 1 0 := by
    apply (HasQuadraticGerm.model 0 1 0).congrFunction
    intro r
    simp only [quadraticModel]
    ring
  have hdirectionRaw := hradius.mul hLQ
  have hdirection : HasQuadraticGerm
      (fun r ↦ r * L r * Q r) 0 2 (l₁ + 2 * q₁) := by
    have hconstant : (0 : ℝ) * (2 * 1) = 0 := by ring
    have hlinear : 0 * (2 * q₁ + l₁ * 1) + 1 * (2 * 1) = 2 := by ring
    have hquadratic :
        0 * (2 * q₂ + l₁ * q₁ + l₂ * 1) +
            1 * (2 * q₁ + l₁ * 1) + 0 * (2 * 1) = l₁ + 2 * q₁ := by
      ring
    have hcoeff := hdirectionRaw.congrCoefficients hconstant hlinear hquadratic
    apply hcoeff.congrFunction
    intro r
    ring
  have htransverseRaw := hS.mul hdirection
  have htransverse : HasQuadraticGerm
      (fun r ↦ S r * (r * L r * Q r)) 0 (-2)
        (-(l₁ + 2 * q₁) + 2 * s₁) := by
    have hconstant : (-1 : ℝ) * 0 = 0 := by ring
    have hlinear : (-1 : ℝ) * 2 + s₁ * 0 = -2 := by ring
    have hquadratic :
        (-1 : ℝ) * (l₁ + 2 * q₁) + s₁ * 2 + s₂ * 0 =
          -(l₁ + 2 * q₁) + 2 * s₁ := by
      ring
    have hcoeff := htransverseRaw.congrCoefficients hconstant hlinear hquadratic
    apply hcoeff.congrFunction
    intro r
    rfl
  have hHU := hH.mul hU
  have hproduct : HasQuadraticGerm (fun r ↦ H r * U r) 1
      (h₁ + u₁) (h₂ + h₁ * u₁ + u₂) := by
    have hconstant : (1 : ℝ) * 1 = 1 := by ring
    have hlinear : 1 * u₁ + h₁ * 1 = h₁ + u₁ := by ring
    have hquadratic :
        1 * u₂ + h₁ * u₁ + h₂ * 1 = h₂ + h₁ * u₁ + u₂ := by
      ring
    have hcoeff := hHU.congrCoefficients hconstant hlinear hquadratic
    apply hcoeff.congrFunction
    intro r
    rfl
  have hcoordinateRaw := hS.mul hproduct
  have hcoordinate : HasQuadraticGerm (fun r ↦ S r * (H r * U r)) (-1)
      (s₁ - h₁ - u₁)
      (s₂ - h₂ - h₁ * u₁ - u₂ + s₁ * (h₁ + u₁)) := by
    have hconstant : (-1 : ℝ) * 1 = -1 := by ring
    have hlinear : (-1 : ℝ) * (h₁ + u₁) + s₁ * 1 =
        s₁ - h₁ - u₁ := by ring
    have hquadratic :
        (-1 : ℝ) * (h₂ + h₁ * u₁ + u₂) + s₁ * (h₁ + u₁) + s₂ * 1 =
          s₂ - h₂ - h₁ * u₁ - u₂ + s₁ * (h₁ + u₁) := by
      ring
    have hcoeff := hcoordinateRaw.congrCoefficients hconstant hlinear hquadratic
    apply hcoeff.congrFunction
    intro r
    rfl
  exact ⟨htransverse, hcoordinate⟩

/-- The named second-leg displacement paths consume the
factor-germ coordinate adapter after the common scale has been established. -/
theorem secondDisplacementCoordinates_quadraticGerms
    {b : ℝ} {L H Q U : ℝ → ℝ}
    {s₁ s₂ l₁ l₂ h₁ h₂ q₁ q₂ u₁ u₂ : ℝ}
    (hS : HasQuadraticGerm (secondDisplacementScale b L H Q U) (-1) s₁ s₂)
    (hL : HasQuadraticGerm L 2 l₁ l₂)
    (hH : HasQuadraticGerm H 1 h₁ h₂)
    (hQ : HasQuadraticGerm Q 1 q₁ q₂)
    (hU : HasQuadraticGerm U 1 u₁ u₂) :
    HasQuadraticGerm (secondDisplacementTransverse b L H Q U) 0 (-2)
        (-(l₁ + 2 * q₁) + 2 * s₁) ∧
      HasQuadraticGerm (secondDisplacementCoordinate b L H Q U) (-1)
        (s₁ - h₁ - u₁)
        (s₂ - h₂ - h₁ * u₁ - u₂ + s₁ * (h₁ + u₁)) := by
  have hpaths := secondDisplacementCoordinates_quadraticGerms_of_scaleGerm
    hS hL hH hQ hU
  apply hpaths.imp
  · intro h
    apply h.congrFunction
    intro r
    rfl
  · intro h
    apply h.congrFunction
    intro r
    rfl

/-- The canonical factor certificates directly produce the
two second-leg normalized displacement coordinate germs. -/
theorem secondDisplacementCoordinates_quadraticGerms_of_factorGerms
    {b : ℝ} {L H Q U : ℝ → ℝ}
    {l₁ l₂ h₁ h₂ q₁ q₂ u₁ u₂ : ℝ}
    (hL : HasQuadraticGerm L 2 l₁ l₂)
    (hH : HasQuadraticGerm H 1 h₁ h₂)
    (hQ : HasQuadraticGerm Q 1 q₁ q₂)
    (hU : HasQuadraticGerm U 1 u₁ u₂) :
    HasQuadraticGerm (secondDisplacementTransverse b L H Q U) 0 (-2)
        (-(l₁ + 2 * q₁) +
          2 * secondDisplacementScaleLinear b l₁ h₁ q₁ u₁) ∧
      HasQuadraticGerm (secondDisplacementCoordinate b L H Q U) (-1)
        (secondDisplacementScaleLinear b l₁ h₁ q₁ u₁ - h₁ - u₁)
        (secondDisplacementScaleQuadratic b l₁ l₂ h₁ h₂ q₁ q₂ u₁ u₂ -
          h₂ - h₁ * u₁ - u₂ +
          secondDisplacementScaleLinear b l₁ h₁ q₁ u₁ * (h₁ + u₁)) := by
  have hN := secondDisplacementNumerator_quadraticGerm
    (L := L) (H := H) (Q := Q) (U := U) hL hH hQ hU
  have hD := secondDisplacementDenominator_quadraticGerm
    (b := b) (L := L) (H := H) (Q := Q) (U := U) hL hH hQ hU
  have hS := secondDisplacementScale_quadraticGerm
    (b := b) hN hD
  have hcoordinates := secondDisplacementCoordinates_quadraticGerms_of_scaleGerm
    hS hL hH hQ hU
  rcases hcoordinates with ⟨htrans, hcoord⟩
  constructor
  · apply htrans.congrCoefficients
    · rfl
    · rfl
    · rfl
  · apply hcoord.congrCoefficients
    · rfl
    · rfl
    · dsimp only [secondDisplacementScaleQuadratic,
        secondDisplacementScaleLinear]
      ring


/-!
The quadratic germ of coordinate zero of the weighted center bracket follows
from the entry germs of the frame and the two normalized displacements.
-/

/-- At each input `z`, the zero coordinate of the weighted center bracket is
`-u₀ z 1 + 2 * (F z 0 0 * u₁ z 1 + F z 0 1 * u₁ z 0)`. -/
@[expose]
def coordZeroOn {α : Type*}
    (F : α → Matrix (Fin 2) (Fin 2) ℝ)
    (u₀ u₁ : α → Fin 2 → ℝ) : α → ℝ :=
  fun z ↦ -(u₀ z 1) +
    2 * (F z 0 0 * u₁ z 1 + F z 0 1 * u₁ z 0)

/-- The zero-coordinate scalar normal form of a weighted center
bracket built from a radius-dependent frame and two displacement paths. -/
@[expose]
def coordZero
    (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (u₀ u₁ : ℝ → Fin 2 → ℝ) : ℝ → ℝ :=
  coordZeroOn F u₀ u₁

/-- The zero-coordinate scalar normal form of the weighted center bracket on the joint
parameter-radius domain, evaluated pointwise on the frame and two normalized displacements. -/
@[expose]
def coordZeroJoint
    (F : ((ℝ × ℝ × ℝ) × ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u₀ u₁ : ((ℝ × ℝ × ℝ) × ℝ) → Fin 2 → ℝ) :
    ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
  coordZeroOn F u₀ u₁

/-- The joint scalar weighted center bracket is `C³` at a parameter-radius point if the
frame entries `(0, 0)` and `(0, 1)`, the first displacement coordinate `1`, and the second
displacement coordinates `0` and `1` are `C³` there. -/
theorem coordZeroJoint_contDiffAt
    {F : ((ℝ × ℝ × ℝ) × ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : ((ℝ × ℝ × ℝ) × ℝ) → Fin 2 → ℝ}
    {z₀ : (ℝ × ℝ × ℝ) × ℝ}
    (hF00 : ContDiffAt ℝ 3 (fun z ↦ F z 0 0) z₀)
    (hF01 : ContDiffAt ℝ 3 (fun z ↦ F z 0 1) z₀)
    (hu₀ : ContDiffAt ℝ 3 (fun z ↦ u₀ z 1) z₀)
    (hu₁₀ : ContDiffAt ℝ 3 (fun z ↦ u₁ z 0) z₀)
    (hu₁₁ : ContDiffAt ℝ 3 (fun z ↦ u₁ z 1) z₀) :
    ContDiffAt ℝ 3 (coordZeroJoint F u₀ u₁) z₀ := by
  have hfirst : ContDiffAt ℝ 3 (fun z ↦ F z 0 0 * u₁ z 1) z₀ :=
    hF00.mul hu₁₁
  have hsecond : ContDiffAt ℝ 3 (fun z ↦ F z 0 1 * u₁ z 0) z₀ :=
    hF01.mul hu₁₀
  have hsum : ContDiffAt ℝ 3
      (fun z ↦ F z 0 0 * u₁ z 1 + F z 0 1 * u₁ z 0) z₀ :=
    hfirst.add hsecond
  have hscaled : ContDiffAt ℝ 3
      (fun z ↦ 2 * (F z 0 0 * u₁ z 1 + F z 0 1 * u₁ z 0)) z₀ :=
    (contDiffAt_const (x := z₀) (c := (2 : ℝ))).mul hsum
  have hnegative : ContDiffAt ℝ 3 (fun z ↦ -(u₀ z 1)) z₀ :=
    hu₀.neg
  have hresult := hnegative.add hscaled
  change ContDiffAt ℝ 3
    (fun z ↦ -(u₀ z 1) +
      2 * (F z 0 0 * u₁ z 1 + F z 0 1 * u₁ z 0)) z₀
  exact hresult

/-- Analyticity at a parameter-radius point of the frame entries `(0, 0)` and `(0, 1)`,
the first displacement coordinate `1`, and the second displacement coordinates `0` and `1`
gives joint `C³` regularity of the scalar weighted center bracket at that point. -/
theorem coordZeroJoint_contDiffAt_of_analyticEntries
    {F : ((ℝ × ℝ × ℝ) × ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : ((ℝ × ℝ × ℝ) × ℝ) → Fin 2 → ℝ}
    {z₀ : (ℝ × ℝ × ℝ) × ℝ}
    (hF00 : AnalyticAt ℝ (fun z ↦ F z 0 0) z₀)
    (hF01 : AnalyticAt ℝ (fun z ↦ F z 0 1) z₀)
    (hu₀ : AnalyticAt ℝ (fun z ↦ u₀ z 1) z₀)
    (hu₁₀ : AnalyticAt ℝ (fun z ↦ u₁ z 0) z₀)
    (hu₁₁ : AnalyticAt ℝ (fun z ↦ u₁ z 1) z₀) :
    ContDiffAt ℝ 3 (coordZeroJoint F u₀ u₁) z₀ := by
  have hF00' : ContDiffAt ℝ 3 (fun z ↦ F z 0 0) z₀ := hF00.contDiffAt
  have hF01' : ContDiffAt ℝ 3 (fun z ↦ F z 0 1) z₀ := hF01.contDiffAt
  have hu₀' : ContDiffAt ℝ 3 (fun z ↦ u₀ z 1) z₀ := hu₀.contDiffAt
  have hu₁₀' : ContDiffAt ℝ 3 (fun z ↦ u₁ z 0) z₀ := hu₁₀.contDiffAt
  have hu₁₁' : ContDiffAt ℝ 3 (fun z ↦ u₁ z 1) z₀ := hu₁₁.contDiffAt
  exact coordZeroJoint_contDiffAt
    hF00' hF01' hu₀' hu₁₀' hu₁₁'

/-- Projecting a weighted center bracket to coordinate zero gives
the scalar normal form `coordZero`, with no assumptions on the frame or paths. -/
theorem coord_zero_apply
    (F : Matrix (Fin 2) (Fin 2) ℝ)
    (u₀ u₁ : Fin 2 → ℝ) :
    (weightedCenterBracket F u₀ u₁) 0 =
      -(u₀ 1) + 2 * (F 0 0 * u₁ 1 + F 0 1 * u₁ 0) := by
  simp [weightedCenterBracket, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- A raw bracket certificate transports its zero coordinate to
the scalar `coordZero` normal form after frame and displacement projections are identified. -/
theorem bracketCertificate_bracket_zero_eq_coordZero
    {b r : ℝ} {state : ℝ × ℝ × ℝ}
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : ℝ → Fin 2 → ℝ}
    (certificate : CenterRaw.BracketCertificate b r state)
    (hF : CenterRaw.firstFrame b state = F r)
    (h₀ : certificate.firstNormalized = u₀ r)
    (h₁ : certificate.secondNormalized = u₁ r) :
    certificate.bracket 0 = coordZero F u₀ u₁ r := by
  calc
    certificate.bracket 0 =
        weightedCenterBracket (CenterRaw.firstFrame b state)
          certificate.firstNormalized certificate.secondNormalized 0 := rfl
    _ = weightedCenterBracket (F r) (u₀ r) (u₁ r) 0 := by
      rw [hF, h₀, h₁]
    _ = coordZero F u₀ u₁ r := by
      simpa only [coordZero, coordZeroOn] using
        coord_zero_apply (F r) (u₀ r) (u₁ r)

/-- Entry-wise quadratic germs of the frame and normalized
displacements combine into a quadratic germ for the scalar weighted bracket. -/
theorem coordZero_quadraticGerm
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : ℝ → Fin 2 → ℝ}
    {f₁ f₂ g₁ g₂ a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ}
    (hF00 : HasQuadraticGerm (fun r ↦ F r 0 0) 1 f₁ f₂)
    (hF01 : HasQuadraticGerm (fun r ↦ F r 0 1) 0 g₁ g₂)
    (hu₀ : HasQuadraticGerm (fun r ↦ u₀ r 1) a₀ a₁ a₂)
    (hu₁₀ : HasQuadraticGerm (fun r ↦ u₁ r 0) b₀ b₁ b₂)
    (hu₁₁ : HasQuadraticGerm (fun r ↦ u₁ r 1) c₀ c₁ c₂)
    (hbase : -a₀ + 2 * (1 * c₀ + 0 * b₀) = 0) :
    HasQuadraticGerm (coordZero F u₀ u₁) 0
      (-a₁ + 2 * (f₁ * c₀ + c₁ + g₁ * b₀))
      (-a₂ + 2 * (c₂ + f₁ * c₁ + f₂ * c₀ + g₁ * b₁ + g₂ * b₀)) := by
  have hfirstProduct := hF00.mul hu₁₁
  have hsecondProduct := hF01.mul hu₁₀
  have hproducts := hfirstProduct.add hsecondProduct
  have hscaled := hproducts.constMul 2
  have hnegative := hu₀.neg
  have hsum := hnegative.add hscaled
  have hconstant : -a₀ + 2 * (1 * c₀ + 0 * b₀) = 0 := by
    exact hbase
  have hlinear :
      (-a₁) + 2 * (1 * c₁ + f₁ * c₀ + (0 * b₁ + g₁ * b₀)) =
        -a₁ + 2 * (f₁ * c₀ + c₁ + g₁ * b₀) := by
    ring
  have hquadratic :
      (-a₂) + 2 *
          ((1 * c₂ + f₁ * c₁ + f₂ * c₀) +
            (0 * b₂ + g₁ * b₁ + g₂ * b₀)) =
        -a₂ + 2 * (c₂ + f₁ * c₁ + f₂ * c₀ + g₁ * b₁ + g₂ * b₀) := by
    ring
  have hcoeff := hsum.congrCoefficients hconstant hlinear hquadratic
  apply hcoeff.congrFunction
  intro r
  simp only [coordZero, coordZeroOn]

/-- A quadratic germ for the scalar normal form transfers to the
actual zero-coordinate weighted bracket through the projection identity. -/
theorem weighted_coord_zero_quadraticGerm
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {u₀ u₁ : ℝ → Fin 2 → ℝ}
    {f₁ f₂ g₁ g₂ a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ}
    (hF00 : HasQuadraticGerm (fun r ↦ F r 0 0) 1 f₁ f₂)
    (hF01 : HasQuadraticGerm (fun r ↦ F r 0 1) 0 g₁ g₂)
    (hu₀ : HasQuadraticGerm (fun r ↦ u₀ r 1) a₀ a₁ a₂)
    (hu₁₀ : HasQuadraticGerm (fun r ↦ u₁ r 0) b₀ b₁ b₂)
    (hu₁₁ : HasQuadraticGerm (fun r ↦ u₁ r 1) c₀ c₁ c₂)
    (hbase : -a₀ + 2 * (1 * c₀ + 0 * b₀) = 0) :
    HasQuadraticGerm
      (fun r ↦ (weightedCenterBracket (F r) (u₀ r) (u₁ r)) 0) 0
      (-a₁ + 2 * (f₁ * c₀ + c₁ + g₁ * b₀))
      (-a₂ + 2 * (c₂ + f₁ * c₁ + f₂ * c₀ + g₁ * b₁ + g₂ * b₀)) := by
  have hscalar := coordZero_quadraticGerm hF00 hF01 hu₀ hu₁₀ hu₁₁ hbase
  apply hscalar.congrFunction
  intro r
  exact coord_zero_apply (F r) (u₀ r) (u₁ r)

/-- Joint radius regularity restricts to the corresponding scalar
slice at a fixed parameter, preserving the order of differentiability. -/
theorem radiusSlice_contDiffAt
    {W : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (θ : ℝ × ℝ × ℝ)
    (hW : ContDiffAt ℝ 3 (Function.uncurry W) (θ, 0)) :
    ContDiffAt ℝ 3 (W θ) 0 := by
  have hpath : ContDiffAt ℝ 3 (fun r : ℝ ↦ (θ, r)) 0 := by
    fun_prop
  have hcomp := hW.comp 0 hpath
  have hfun : Function.uncurry W ∘ Prod.mk θ = W θ := by
    funext r
    rfl
  rw [hfun] at hcomp
  exact hcomp

/-- A cubic-regular scalar bracket germ with zero base value
and linear coefficient `κ` yields the two-term radius germ `[0, κ]` used by the
compact quotient transport. -/
theorem truncatedGerm_of_coordZero_quadraticGerm
    {W : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {K : Set (ℝ × ℝ × ℝ)}
    {κ c : (ℝ × ℝ × ℝ) → ℝ}
    (hregular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 3 (Function.uncurry W) (θ, 0))
    (hgerm : ∀ θ, θ ∈ K →
      HasQuadraticGerm (W θ) 0 (κ θ) (c θ)) :
    IndependentRadiusTruncatedGerm W K 2
      (fun n θ ↦ (![0, κ θ] : Fin 2 → ℝ) n) := by
  have horder : (2 : WithTop ENat) ≤ (3 : WithTop ENat) := by
    norm_num
  have hregular₂ : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 2 (Function.uncurry W) (θ, 0) := by
    intro θ hθ
    exact (hregular θ hθ).of_le horder
  have hzero : ∀ θ, θ ∈ K → W θ 0 = 0 := by
    intro θ hθ
    have hslice := radiusSlice_contDiffAt θ (hregular θ hθ)
    have hcoeff :=
      (hgerm θ hθ).iteratedDeriv_coefficients_of_contDiffAt hslice
    have hvalue : iteratedDeriv 0 (W θ) 0 = 0 := hcoeff.1
    simpa only [iteratedDeriv_zero] using hvalue
  have hlinear : ∀ θ, θ ∈ K → iteratedDeriv 1 (W θ) 0 = κ θ := by
    intro θ hθ
    have hslice := radiusSlice_contDiffAt θ (hregular θ hθ)
    have hcoeff :=
      (hgerm θ hθ).iteratedDeriv_coefficients_of_contDiffAt hslice
    exact hcoeff.2.1
  have htruncated := independentRadiusTruncatedGerm_of_twoDerivativeData
    (f := W) (K := K) (c₀ := fun _ ↦ 0) (c₁ := κ)
    hregular₂ hzero hlinear
  simpa only using htruncated

end WeightedCenterBracket

/-- The low first-leg spectral factor as a function of the independent radius at fixed `θ`. -/
@[expose]
def centerSecondDisplacementLow (θ : ℝ × ℝ × ℝ) : ℝ → ℝ :=
  fun r ↦ (independentRadiusFirstSpectral (θ, r)).1

/-- The high first-leg spectral factor as a function of the independent radius at fixed `θ`. -/
@[expose]
def centerSecondDisplacementHigh (θ : ℝ × ℝ × ℝ) : ℝ → ℝ :=
  fun r ↦ (independentRadiusFirstSpectral (θ, r)).2

/-- The low first-leg gradient factor as a function of the independent radius at fixed `θ`. -/
@[expose]
def centerSecondDisplacementGradientLow (θ : ℝ × ℝ × ℝ) : ℝ → ℝ :=
  fun r ↦ (independentRadiusFirstGradient (θ, r)).1

/-- The high first-leg gradient factor as a function of the independent radius at fixed `θ`. -/
@[expose]
def centerSecondDisplacementGradientHigh (θ : ℝ × ℝ × ℝ) : ℝ → ℝ :=
  fun r ↦ (independentRadiusFirstGradient (θ, r)).2

/-- The common scalar quotient in both coordinates of the second normalized displacement
along the independent-radius path at fixed `θ`. -/
@[expose]
def centerSecondDisplacementScale (θ : ℝ × ℝ × ℝ) : ℝ → ℝ :=
  WeightedCenterBracket.secondDisplacementScale θ.1
    (centerSecondDisplacementLow θ) (centerSecondDisplacementHigh θ)
    (centerSecondDisplacementGradientLow θ) (centerSecondDisplacementGradientHigh θ)

/-- The linear coefficient at radius zero of the canonical second-leg displacement scale,
computed from the four first-leg factor germs at fixed `θ`. -/
@[expose]
def centerSecondDisplacementScaleLinearCoeff (θ : ℝ × ℝ × ℝ) : ℝ :=
  WeightedCenterBracket.secondDisplacementScaleLinear θ.1
    (θ.1 * (2 * θ.2.2 + θ.2.1 + 4))
    (-2 * θ.1) (-2 * θ.1) (θ.1 * (θ.2.1 - 6) / 3)

/-- The quadratic coefficient at radius zero of the canonical second-leg displacement scale,
computed from the four first-leg factor germs at fixed `θ`. -/
@[expose]
def centerSecondDisplacementScaleQuadraticCoeff (θ : ℝ × ℝ × ℝ) : ℝ :=
  WeightedCenterBracket.secondDisplacementScaleQuadratic θ.1
    (θ.1 * (2 * θ.2.2 + θ.2.1 + 4))
    (θ.2.2 * θ.2.1 * θ.1 ^ 2 + 4 * θ.2.2 * θ.1 ^ 2 +
      2 * θ.2.1 * θ.1 ^ 2 - 10 * θ.1 ^ 2 + 2)
    (-2 * θ.1) (6 * θ.1 ^ 2)
    (-2 * θ.1)
    (-2 * θ.2.1 * θ.1 ^ 2 / 3 + 4 * θ.1 ^ 2 - 5 / 2)
    (θ.1 * (θ.2.1 - 6) / 3)
    (-2 * θ.2.2 * θ.1 ^ 2 - θ.2.1 * θ.1 ^ 2 - 1 / 2)

/-- At fixed `θ`, the four first-leg factor germs give the canonical second-leg
displacement quotient a quadratic germ at radius zero with constant coefficient `-1`
and the stated linear and quadratic coefficients. -/
theorem centerSecondDisplacementScale_quadraticGerm (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm (centerSecondDisplacementScale θ) (-1)
      (centerSecondDisplacementScaleLinearCoeff θ)
      (centerSecondDisplacementScaleQuadraticCoeff θ) := by
  obtain ⟨hL, hH, hQ, hU⟩ := independentRadiusFirstFactorQuadraticGerms θ
  have hN := WeightedCenterBracket.secondDisplacementNumerator_quadraticGerm
    hL hH hQ hU
  have hD := WeightedCenterBracket.secondDisplacementDenominator_quadraticGerm
    (b := θ.1)
    hL hH hQ hU
  have hS := WeightedCenterBracket.secondDisplacementScale_quadraticGerm
    (b := θ.1)
    (L := centerSecondDisplacementLow θ)
    (H := centerSecondDisplacementHigh θ)
    (Q := centerSecondDisplacementGradientLow θ)
    (U := centerSecondDisplacementGradientHigh θ)
    hN hD
  have hpath : ∀ r : ℝ,
      centerSecondDisplacementScale θ r =
        WeightedCenterBracket.secondDisplacementScale θ.1
          (centerSecondDisplacementLow θ) (centerSecondDisplacementHigh θ)
          (centerSecondDisplacementGradientLow θ)
          (centerSecondDisplacementGradientHigh θ) r := by
    intro r
    rfl
  have hS' := hS.congrFunction hpath
  apply hS'.congrCoefficients
  · rfl
  · rfl
  · dsimp [centerSecondDisplacementScaleQuadraticCoeff,
      WeightedCenterBracket.secondDisplacementScaleQuadratic]
    ring

/-- The quadratic coefficient of coordinate zero of the second normalized displacement
when the common scale has constant coefficient `-1` and linear coefficient `s₁`. -/
@[expose]
def centerSecondDisplacementTransverseCoeff
    (θ : ℝ × ℝ × ℝ) (s₁ : ℝ) : ℝ :=
  -(θ.1 * (2 * θ.2.2 + θ.2.1 + 4) + 2 * (-2 * θ.1)) + 2 * s₁

/-- The linear coefficient of coordinate one of the second normalized displacement
when the common scale has constant coefficient `-1` and linear coefficient `s₁`. -/
@[expose]
def centerSecondDisplacementCoordinateLinearCoeff
    (θ : ℝ × ℝ × ℝ) (s₁ : ℝ) : ℝ :=
  s₁ - (-2 * θ.1) - θ.1 * (θ.2.1 - 6) / 3

/-- The quadratic coefficient of coordinate one of the second normalized displacement
when the common scale has coefficients `(-1, s₁, s₂)` to quadratic order. -/
@[expose]
def centerSecondDisplacementCoordinateQuadraticCoeff
    (θ : ℝ × ℝ × ℝ) (s₁ s₂ : ℝ) : ℝ :=
  s₂ - 6 * θ.1 ^ 2 - (-2 * θ.1) * (θ.1 * (θ.2.1 - 6) / 3) -
      (-2 * θ.2.2 * θ.1 ^ 2 - θ.2.1 * θ.1 ^ 2 - 1 / 2) +
    s₁ * (-2 * θ.1 + θ.1 * (θ.2.1 - 6) / 3)

namespace CenterRaw

/-- Along the affine input path `p r = 2 + θ.2.1 * θ.1 * r`, both coordinates
of the first normalized displacement have explicit quadratic germs at zero. -/
theorem firstNormalized_quadraticGerms
    (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm
        (fun r ↦
          (CenterRaw.firstNormalizedDisplacement θ.1 r
            (2 + θ.2.1 * θ.1 * r)) 0)
        0 (-2) (4 * θ.1 - 2 * θ.2.1 * θ.1 / 3) ∧
      HasQuadraticGerm
        (fun r ↦
          (CenterRaw.firstNormalizedDisplacement θ.1 r
            (2 + θ.2.1 * θ.1 * r)) 1)
        (-2) (4 * θ.1 - 2 * θ.2.1 * θ.1 / 3)
          (2 + θ.1 ^ 2 * (4 * θ.2.1 / 3 - 8)) := by
  let p : ℝ → ℝ := fun r ↦ 2 + θ.2.1 * θ.1 * r
  have hp : HasQuadraticGerm p 2 (θ.2.1 * θ.1) 0 := by
    apply (HasQuadraticGerm.model 2 (θ.2.1 * θ.1) 0).congrFunction
    intro r
    simp [p, quadraticModel]
  obtain ⟨hcoordinate, htransverse⟩ :=
    WeightedCenterBracket.firstDisplacement_quadraticGerms (b := θ.1) hp
  constructor
  · refine (htransverse.congrCoefficients rfl rfl (by ring)).congrFunction ?_
    intro r
    change firstNormalizedDisplacement θ.1 r (p r) 0 =
      WeightedCenterBracket.firstDisplacementTransverse θ.1 p r
    simp only [WeightedCenterBracket.firstNormalizedDisplacement_coordinatePair,
      Matrix.cons_val_zero]
  · refine (hcoordinate.congrCoefficients rfl (by ring) (by ring)).congrFunction ?_
    intro r
    change firstNormalizedDisplacement θ.1 r (p r) 1 =
      WeightedCenterBracket.firstDisplacementCoordinate θ.1 p r
    simp only [WeightedCenterBracket.firstNormalizedDisplacement_coordinatePair,
      Matrix.cons_val_one, Matrix.cons_val_zero]

/-- If the two coordinates of the second normalized displacement factor pointwise
as `alpha * x` and `alpha * y`, the germs of the three factors give the coordinate
germs by multiplying their quadratic coefficients to order two. -/
theorem secondNormalized_germs_of_mul
    {b : ℝ} {L H Q U alpha x y : ℝ → ℝ}
    {a₀ a₁ a₂ x₀ x₁ x₂ y₀ y₁ y₂ : ℝ}
    (halpha : HasQuadraticGerm alpha a₀ a₁ a₂)
    (hx : HasQuadraticGerm x x₀ x₁ x₂)
    (hy : HasQuadraticGerm y y₀ y₁ y₂)
    (hcoord0 : ∀ r : ℝ,
      (CenterRaw.secondNormalizedDisplacement b r (L r) (H r) (Q r) (U r)) 0 =
        alpha r * x r)
    (hcoord1 : ∀ r : ℝ,
      (CenterRaw.secondNormalizedDisplacement b r (L r) (H r) (Q r) (U r)) 1 =
        alpha r * y r) :
    HasQuadraticGerm
        (fun r ↦
          (CenterRaw.secondNormalizedDisplacement b r (L r) (H r) (Q r) (U r)) 0)
        (a₀ * x₀) (a₀ * x₁ + a₁ * x₀)
          (a₀ * x₂ + a₁ * x₁ + a₂ * x₀) ∧
      HasQuadraticGerm
        (fun r ↦
          (CenterRaw.secondNormalizedDisplacement b r (L r) (H r) (Q r) (U r)) 1)
        (a₀ * y₀) (a₀ * y₁ + a₁ * y₀)
          (a₀ * y₂ + a₁ * y₁ + a₂ * y₀) := by
  have hprod0 := halpha.mul hx
  have hprod1 := halpha.mul hy
  have hcoord0' := hprod0.congrFunction hcoord0
  have hcoord1' := hprod1.congrFunction hcoord1
  exact ⟨hcoord0', hcoord1'⟩

/-- A quadratic germ of the common scale with coefficients `(-1, s₁, s₂)` determines
the quadratic germs at zero of both raw second normalized displacement coordinates
along the independent-radius path at fixed `θ`. -/
theorem secondNormalized_quadraticGerms_of_scaleGerm
    (θ : ℝ × ℝ × ℝ) {s₁ s₂ : ℝ}
    (hscale : HasQuadraticGerm (centerSecondDisplacementScale θ) (-1) s₁ s₂) :
    HasQuadraticGerm
        (fun r ↦
          (CenterRaw.secondNormalizedDisplacement θ.1 r
            (centerSecondDisplacementLow θ r)
            (centerSecondDisplacementHigh θ r)
            (centerSecondDisplacementGradientLow θ r)
            (centerSecondDisplacementGradientHigh θ r)) 0)
        0 (-2) (centerSecondDisplacementTransverseCoeff θ s₁) ∧
      HasQuadraticGerm
        (fun r ↦
          (CenterRaw.secondNormalizedDisplacement θ.1 r
            (centerSecondDisplacementLow θ r)
            (centerSecondDisplacementHigh θ r)
            (centerSecondDisplacementGradientLow θ r)
            (centerSecondDisplacementGradientHigh θ r)) 1)
        (-1) (centerSecondDisplacementCoordinateLinearCoeff θ s₁)
          (centerSecondDisplacementCoordinateQuadraticCoeff θ s₁ s₂) := by
  obtain ⟨hL, hH, hQ, hU⟩ := independentRadiusFirstFactorQuadraticGerms θ
  obtain ⟨htransverse, hcoordinate⟩ :=
    WeightedCenterBracket.secondDisplacementCoordinates_quadraticGerms
      (b := θ.1)
      (L := centerSecondDisplacementLow θ) (H := centerSecondDisplacementHigh θ)
      (Q := centerSecondDisplacementGradientLow θ) (U := centerSecondDisplacementGradientHigh θ)
      hscale hL hH hQ hU
  constructor
  · refine (htransverse.congrCoefficients rfl rfl (by rfl)).congrFunction ?_
    intro r
    simp only [WeightedCenterBracket.secondNormalizedDisplacement_coordinatePair,
      Matrix.cons_val_zero]
  · refine (hcoordinate.congrCoefficients rfl (by rfl) (by rfl)).congrFunction ?_
    intro r
    simp only [WeightedCenterBracket.secondNormalizedDisplacement_coordinatePair,
      Matrix.cons_val_one, Matrix.cons_val_zero]

end CenterRaw

/-- The first-leg low frame along the mixed parameter-radius path, formed from
the low eigenvector of the symmetric metric specified by the first metric triple. -/
@[expose]
def canonicalFirstFrame (θ : ℝ × ℝ × ℝ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  EuclideanPlane.frame
    (RealSymmetric2.lowVector
      (independentRadiusFirstMetricTriple (θ, r)).1
      (independentRadiusFirstMetricTriple (θ, r)).2.1
      (independentRadiusFirstMetricTriple (θ, r)).2.2)

/-- The first-leg normalized displacement along the parameter-radius path with
affine input `2 + θ.2.1 * θ.1 * r`. -/
@[expose]
def canonicalFirstNormalizedDisplacement (θ : ℝ × ℝ × ℝ) (r : ℝ) : Fin 2 → ℝ :=
  CenterRaw.firstNormalizedDisplacement θ.1 r
    (2 + θ.2.1 * θ.1 * r)

/-- If the second displacement coordinates have quadratic germs with constant
coefficients `0` and `-1`, the canonical first-leg frame and displacement
give the zero-constant quadratic germ of coordinate zero of the weighted
center bracket with those second-leg coefficients. -/
theorem canonicalFirstBracket_quadraticGerm
    (θ : ℝ × ℝ × ℝ)
    {uSecond : ℝ → Fin 2 → ℝ}
    {b₁ b₂ c₁ c₂ : ℝ}
    (hb : HasQuadraticGerm (fun r ↦ uSecond r 0) 0 b₁ b₂)
    (hc : HasQuadraticGerm (fun r ↦ uSecond r 1) (-1) c₁ c₂) :
    HasQuadraticGerm
      (fun r ↦
        (weightedCenterBracket
          (canonicalFirstFrame θ r)
          (canonicalFirstNormalizedDisplacement θ r)
          (uSecond r)) 0)
      0
      (-(4 * θ.1 - 2 * θ.2.1 * θ.1 / 3) + 2 * c₁)
      (-(2 + θ.1 ^ 2 * (4 * θ.2.1 / 3 - 8)) +
        2 * (c₂ + 1 / 2 + b₁)) := by
  obtain ⟨hF00, hF01, _, _⟩ := independentRadiusFirstFrameQuadraticGerms θ
  have hgerm := WeightedCenterBracket.weighted_coord_zero_quadraticGerm
    (F := canonicalFirstFrame θ) (u₀ := canonicalFirstNormalizedDisplacement θ)
    hF00 hF01 (CenterRaw.firstNormalized_quadraticGerms θ).2 hb hc (by ring)
  exact hgerm.congrCoefficients rfl (by ring) (by ring)

/-- The canonical second normalized displacement vector at radius `r` consists of
the raw displacement coordinates assembled from the four independent-radius
first factors, two spectral and two gradient factors. -/
@[expose]
def canonicalSecondNormalizedDisplacement
    (θ : ℝ × ℝ × ℝ) (r : ℝ) : Fin 2 → ℝ :=
  ![
    (CenterRaw.secondNormalizedDisplacement θ.1 r
      (centerSecondDisplacementLow θ r)
      (centerSecondDisplacementHigh θ r)
      (centerSecondDisplacementGradientLow θ r)
      (centerSecondDisplacementGradientHigh θ r)) 0,
    (CenterRaw.secondNormalizedDisplacement θ.1 r
      (centerSecondDisplacementLow θ r)
      (centerSecondDisplacementHigh θ r)
      (centerSecondDisplacementGradientLow θ r)
      (centerSecondDisplacementGradientHigh θ r)) 1
  ]

/-- Coordinate zero of the weighted center bracket of the canonical first frame
and the two canonical normalized displacements along the parameter-radius path. -/
@[expose]
def canonicalCenterBracket (θ : ℝ × ℝ × ℝ) : ℝ → ℝ :=
  fun r ↦
    (weightedCenterBracket
      (canonicalFirstFrame θ r)
      (canonicalFirstNormalizedDisplacement θ r)
      (canonicalSecondNormalizedDisplacement θ r)) 0

/-- The uncurried canonical center bracket equals the joint scalar normal form
evaluated on the canonical first frame and the two canonical normalized displacements. -/
theorem canonicalCenterBracket_uncurry_eq_coordZeroJoint :
    Function.uncurry canonicalCenterBracket =
      WeightedCenterBracket.coordZeroJoint
        (fun z ↦ canonicalFirstFrame z.1 z.2)
        (fun z ↦ canonicalFirstNormalizedDisplacement z.1 z.2)
        (fun z ↦ canonicalSecondNormalizedDisplacement z.1 z.2) := by
  funext z
  dsimp [canonicalCenterBracket, WeightedCenterBracket.coordZeroJoint,
    WeightedCenterBracket.coordZeroOn]
  exact WeightedCenterBracket.coord_zero_apply
    (canonicalFirstFrame z.1 z.2)
    (canonicalFirstNormalizedDisplacement z.1 z.2)
    (canonicalSecondNormalizedDisplacement z.1 z.2)

/-- The canonical weighted center bracket is jointly `C³` at a parameter-radius point
if the canonical first frame entries `(0, 0)` and `(0, 1)`, the first normalized displacement
coordinate `1`, and the second normalized displacement coordinates `0` and `1` are `C³` there. -/
theorem canonicalCenterBracket_contDiffAt
    {z₀ : (ℝ × ℝ × ℝ) × ℝ}
    (hF00 : ContDiffAt ℝ 3
      (fun z ↦ (canonicalFirstFrame z.1 z.2) 0 0) z₀)
    (hF01 : ContDiffAt ℝ 3
      (fun z ↦ (canonicalFirstFrame z.1 z.2) 0 1) z₀)
    (hu₀ : ContDiffAt ℝ 3
      (fun z ↦ (canonicalFirstNormalizedDisplacement z.1 z.2) 1) z₀)
    (hu₁₀ : ContDiffAt ℝ 3
      (fun z ↦ (canonicalSecondNormalizedDisplacement z.1 z.2) 0) z₀)
    (hu₁₁ : ContDiffAt ℝ 3
      (fun z ↦ (canonicalSecondNormalizedDisplacement z.1 z.2) 1) z₀) :
    ContDiffAt ℝ 3 (Function.uncurry canonicalCenterBracket) z₀ := by
  rw [canonicalCenterBracket_uncurry_eq_coordZeroJoint]
  exact WeightedCenterBracket.coordZeroJoint_contDiffAt hF00 hF01 hu₀ hu₁₀ hu₁₁

/-- Analyticity at a parameter-radius point of the canonical first frame entries `(0, 0)`
and `(0, 1)`, the first normalized displacement coordinate `1`, and the second normalized
displacement coordinates `0` and `1` gives joint `C³` regularity of the canonical weighted
center bracket at that point, as required for quadratic germ transport. -/
theorem canonicalCenterBracket_contDiffAt_of_analyticEntries
    {z₀ : (ℝ × ℝ × ℝ) × ℝ}
    (hF00 : AnalyticAt ℝ
      (fun z ↦ (canonicalFirstFrame z.1 z.2) 0 0) z₀)
    (hF01 : AnalyticAt ℝ
      (fun z ↦ (canonicalFirstFrame z.1 z.2) 0 1) z₀)
    (hu₀ : AnalyticAt ℝ
      (fun z ↦ (canonicalFirstNormalizedDisplacement z.1 z.2) 1) z₀)
    (hu₁₀ : AnalyticAt ℝ
      (fun z ↦ (canonicalSecondNormalizedDisplacement z.1 z.2) 0) z₀)
    (hu₁₁ : AnalyticAt ℝ
      (fun z ↦ (canonicalSecondNormalizedDisplacement z.1 z.2) 1) z₀) :
    ContDiffAt ℝ 3 (Function.uncurry canonicalCenterBracket) z₀ := by
  have hF00' : ContDiffAt ℝ 3
      (fun z ↦ (canonicalFirstFrame z.1 z.2) 0 0) z₀ :=
    hF00.contDiffAt (n := 3)
  have hF01' : ContDiffAt ℝ 3
      (fun z ↦ (canonicalFirstFrame z.1 z.2) 0 1) z₀ :=
    hF01.contDiffAt (n := 3)
  have hu₀' : ContDiffAt ℝ 3
      (fun z ↦ (canonicalFirstNormalizedDisplacement z.1 z.2) 1) z₀ :=
    hu₀.contDiffAt (n := 3)
  have hu₁₀' : ContDiffAt ℝ 3
      (fun z ↦ (canonicalSecondNormalizedDisplacement z.1 z.2) 0) z₀ :=
    hu₁₀.contDiffAt (n := 3)
  have hu₁₁' : ContDiffAt ℝ 3
      (fun z ↦ (canonicalSecondNormalizedDisplacement z.1 z.2) 1) z₀ :=
    hu₁₁.contDiffAt (n := 3)
  exact canonicalCenterBracket_contDiffAt
    hF00' hF01' hu₀' hu₁₀' hu₁₁'

/-- The linear coefficient of the canonical center bracket when the common
second-leg scale has linear coefficient `s₁` and constant coefficient `-1`. -/
@[expose]
def canonicalCenterBracketLinearCoeff
    (θ : ℝ × ℝ × ℝ) (s₁ : ℝ) : ℝ :=
  -(4 * θ.1 - 2 * θ.2.1 * θ.1 / 3) +
    2 * centerSecondDisplacementCoordinateLinearCoeff θ s₁

/-- The quadratic coefficient of the canonical center bracket when the common
second-leg scale has germ coefficients `(-1, s₁, s₂)`. -/
@[expose]
def canonicalCenterBracketQuadraticCoeff
    (θ : ℝ × ℝ × ℝ) (s₁ s₂ : ℝ) : ℝ :=
  -(2 + θ.1 ^ 2 * (4 * θ.2.1 / 3 - 8)) +
    2 * (centerSecondDisplacementCoordinateQuadraticCoeff θ s₁ s₂ +
      1 / 2 - 2)

/-- A quadratic germ of the common second-leg scale with coefficients
`(-1, s₁, s₂)` determines the quadratic germ at zero of the canonical weighted
center bracket, with zero constant coefficient. -/
theorem canonicalCenterBracket_quadraticGerm_of_scaleCertificate
    (θ : ℝ × ℝ × ℝ) {s₁ s₂ : ℝ}
    (hscale : HasQuadraticGerm (centerSecondDisplacementScale θ) (-1) s₁ s₂) :
    HasQuadraticGerm (canonicalCenterBracket θ) 0
      (canonicalCenterBracketLinearCoeff θ s₁)
      (canonicalCenterBracketQuadraticCoeff θ s₁ s₂) := by
  have hsecond :=
    CenterRaw.secondNormalized_quadraticGerms_of_scaleGerm
      θ hscale
  let uSecond : ℝ → Fin 2 → ℝ := canonicalSecondNormalizedDisplacement θ
  have hu0 : HasQuadraticGerm (fun r ↦ uSecond r 0) 0 (-2)
      (centerSecondDisplacementTransverseCoeff θ s₁) := by
    simpa [uSecond, canonicalSecondNormalizedDisplacement] using hsecond.1
  have hu1 : HasQuadraticGerm (fun r ↦ uSecond r 1) (-1)
      (centerSecondDisplacementCoordinateLinearCoeff θ s₁)
      (centerSecondDisplacementCoordinateQuadraticCoeff θ s₁ s₂) := by
    simpa [uSecond, canonicalSecondNormalizedDisplacement] using hsecond.2
  have hbracket := canonicalFirstBracket_quadraticGerm θ hu0 hu1
  have hlinear :
      -(4 * θ.1 - 2 * θ.2.1 * θ.1 / 3) +
          2 * centerSecondDisplacementCoordinateLinearCoeff θ s₁ =
        canonicalCenterBracketLinearCoeff θ s₁ := by
    rfl
  have hquadratic :
      -(2 + θ.1 ^ 2 * (4 * θ.2.1 / 3 - 8)) +
          2 * (centerSecondDisplacementCoordinateQuadraticCoeff θ s₁ s₂ +
            1 / 2 - 2) =
        canonicalCenterBracketQuadraticCoeff θ s₁ s₂ := by
    rfl
  have hcoeff := hbracket.congrCoefficients rfl hlinear hquadratic
  apply hcoeff.congrFunction
  intro r
  rfl

/-- At fixed `θ`, the explicit second-leg displacement scale germ determines the quadratic
germ of the canonical weighted center bracket at radius zero, with constant coefficient `0`. -/
theorem canonicalCenterBracket_quadraticGerm (θ : ℝ × ℝ × ℝ) :
    HasQuadraticGerm (canonicalCenterBracket θ) 0
      (canonicalCenterBracketLinearCoeff θ (centerSecondDisplacementScaleLinearCoeff θ))
      (canonicalCenterBracketQuadraticCoeff θ
        (centerSecondDisplacementScaleLinearCoeff θ)
        (centerSecondDisplacementScaleQuadraticCoeff θ)) := by
  exact canonicalCenterBracket_quadraticGerm_of_scaleCertificate θ
    (centerSecondDisplacementScale_quadraticGerm θ)

end DFP.TwoLeg.Mixed
