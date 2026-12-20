/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawObservable
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CanonicalFrameSlope
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.WeightedCenterBracketGerm
import all ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawObservable
import all ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawCenterFrame
import all ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.WeightedCenterBracketGerm
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
import ReasLib.LinearAlgebra.Matrix.EntryRatio
import ReasLib.LinearAlgebra.Matrix.RealSymmetric2.Eigenframe
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterDrift
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusTransport
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import all ReasLib.Optimization.DFP.TwoPhaseControls
import Mathlib.Tactic.FinCases

/-!
# Comparison of raw and canonical frame slopes

The raw relative-frame slope is an entry ratio of the product of the two oriented
eigenframes. The ratio is invariant under independent sign changes of the frames.
This identifies the raw slope with the canonical slope when the low-vector
denominators are nonzero and the two low eigenvalues have the prescribed
radius-squared normalization.

`RawFrameSlopeData` records these conditions. The module derives certificates on the
projection domain with positivity of the low second-gradient coordinate and treats
zero radius separately, where both slopes vanish. Taking the arctangent gives the
corresponding equality of frame angles.
-/

public section

noncomputable section

open scoped EuclideanSpace Matrix

namespace DFP.TwoLeg.Mixed

/-- The first oriented frame in the public raw-angle normal
form, expressed as a state projection rather than a large evaluator term. -/
@[expose]
def mixedIndependentRawFirstFrame
    (b r p h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  CenterRaw.firstFrame b (r, p, h)

/-- The second oriented frame in the public raw-angle normal
form, expressed as a state projection rather than a large evaluator term. -/
@[expose]
def mixedIndependentRawSecondFrame
    (b r p h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let step := CenterRaw.secondStep b (r, p, h)
  OrientedEigenframe.frame (step.1 0 0) (step.1 0 1) (step.1 1 1)
    (WithLp.toLp 2 step.2.1)

/-- The public raw relative-frame matrix is the product of
the two named frame projections. -/
theorem mixedIndependentRawFrameAngleMatrix_eq_frameProduct
    (b r p h : ℝ) :
    _root_.DFP.TwoLeg.Mixed.mixedRawFrameAngleMatrix b r p h =
      mixedIndependentRawFirstFrame b r p h *
        mixedIndependentRawSecondFrame b r p h := by
  unfold _root_.DFP.TwoLeg.Mixed.mixedRawFrameAngleMatrix mixedIndependentRawFirstFrame
    mixedIndependentRawSecondFrame CenterRaw.secondStep CenterRaw.secondMetric
    CenterRaw.secondGradient CenterRaw.firstFrame CenterRaw.firstStep
    CenterRaw.initialMetric CenterRaw.initialGradient
  rfl

/-- The canonical second frame is the oriented frame of the low eigenvector of the second
independent-radius metric. -/
@[expose]
def canonicalSecondFrame
    (θ : ℝ × ℝ × ℝ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  EuclideanPlane.frame
    (RealSymmetric2.lowVector
      (independentRadiusSecondMetricTriple (θ, r)).1
      (independentRadiusSecondMetricTriple (θ, r)).2.1
      (independentRadiusSecondMetricTriple (θ, r)).2.2)

/-- The canonical relative-frame slope vanishes at zero radius. -/
theorem canonicalFrameSlope_zero (θ : ℝ × ℝ × ℝ) :
    canonicalFrameSlope θ 0 = 0 := by
  simp [canonicalFrameSlope, canonicalFrameSlopeFirstE,
    canonicalFrameSlopeFirstX, canonicalFrameSlopeSecondE,
    canonicalFrameSlopeSecondX, independentRadiusFirstMetricTriple_zero,
    independentRadiusSecondMetricTriple_zero,
    independentRadiusFirstSpectral_zero, independentRadiusSecondSpectral_zero]

/-- The raw and canonical relative-frame slopes agree on
the zero-radius branch, before any punctured denominator certificate is used. -/
theorem mixedIndependentRawFrameAngleSlopeAlongInput_zero_eq_canonicalFrameSlope
    (θ : ℝ × ℝ × ℝ) :
    _root_.DFP.TwoLeg.Mixed.mixedIndependentRawFrameAngleSlopeAlongInput θ 0 = canonicalFrameSlope θ 0 := by
  rw [_root_.DFP.TwoLeg.Mixed.mixedIndependentRawFrameAngleSlopeAlongInput_zero, canonicalFrameSlope_zero]

/-- After the physical low eigenvalues are normalized by
their radius factors, the canonical frame product realizes `canonicalFrameSlope`. -/
theorem canonicalFrameProduct_entryRatio_eq_canonicalFrameSlope
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (h₁ : RealSymmetric2.lowDenom
      (independentRadiusFirstMetricTriple (θ, r)).1
      (independentRadiusFirstMetricTriple (θ, r)).2.1
      (independentRadiusFirstMetricTriple (θ, r)).2.2 ≠ 0)
    (h₂ : RealSymmetric2.lowDenom
      (independentRadiusSecondMetricTriple (θ, r)).1
      (independentRadiusSecondMetricTriple (θ, r)).2.1
      (independentRadiusSecondMetricTriple (θ, r)).2.2 ≠ 0)
    (hlow₁ : RealSymmetric2.low
      (independentRadiusFirstMetricTriple (θ, r)).1
      (independentRadiusFirstMetricTriple (θ, r)).2.1
      (independentRadiusFirstMetricTriple (θ, r)).2.2 =
        r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1)
    (hlow₂ : RealSymmetric2.low
      (independentRadiusSecondMetricTriple (θ, r)).1
      (independentRadiusSecondMetricTriple (θ, r)).2.1
      (independentRadiusSecondMetricTriple (θ, r)).2.2 =
        r ^ 2 * (independentRadiusSecondSpectral (θ, r)).1) :
    (canonicalFirstFrame θ r * canonicalSecondFrame θ r) 1 0 /
      (canonicalFirstFrame θ r * canonicalSecondFrame θ r) 0 0 =
        canonicalFrameSlope θ r := by
  have hratio := RealSymmetric2.lowFrameProduct_entryRatio
    (a₁ := (independentRadiusFirstMetricTriple (θ, r)).1)
    (b₁ := (independentRadiusFirstMetricTriple (θ, r)).2.1)
    (d₁ := (independentRadiusFirstMetricTriple (θ, r)).2.2)
    (a₂ := (independentRadiusSecondMetricTriple (θ, r)).1)
    (b₂ := (independentRadiusSecondMetricTriple (θ, r)).2.1)
    (d₂ := (independentRadiusSecondMetricTriple (θ, r)).2.2) h₁ h₂
  rw [hlow₁, hlow₂] at hratio
  simpa only [canonicalFirstFrame, canonicalSecondFrame,
    canonicalFrameSlope, canonicalFrameSlopeFirstE,
    canonicalFrameSlopeFirstX, canonicalFrameSlopeSecondE,
    canonicalFrameSlopeSecondX] using hratio

/-- The raw slope agrees with the canonical slope when both raw frames agree up to
independent signs, both low-vector denominators are nonzero, and both low eigenvalues have
the prescribed radius scaling. -/
theorem rawAngleSlope_eq_canonical_of_signedFrame
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hfirst :
      mixedIndependentRawFirstFrame θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          canonicalFirstFrame θ r ∨
      mixedIndependentRawFirstFrame θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          -canonicalFirstFrame θ r)
    (hsecond :
      mixedIndependentRawSecondFrame θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          canonicalSecondFrame θ r ∨
      mixedIndependentRawSecondFrame θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          -canonicalSecondFrame θ r)
    (h₁ : RealSymmetric2.lowDenom
      (independentRadiusFirstMetricTriple (θ, r)).1
      (independentRadiusFirstMetricTriple (θ, r)).2.1
      (independentRadiusFirstMetricTriple (θ, r)).2.2 ≠ 0)
    (h₂ : RealSymmetric2.lowDenom
      (independentRadiusSecondMetricTriple (θ, r)).1
      (independentRadiusSecondMetricTriple (θ, r)).2.1
      (independentRadiusSecondMetricTriple (θ, r)).2.2 ≠ 0)
    (hlow₁ : RealSymmetric2.low
      (independentRadiusFirstMetricTriple (θ, r)).1
      (independentRadiusFirstMetricTriple (θ, r)).2.1
      (independentRadiusFirstMetricTriple (θ, r)).2.2 =
        r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1)
    (hlow₂ : RealSymmetric2.low
      (independentRadiusSecondMetricTriple (θ, r)).1
      (independentRadiusSecondMetricTriple (θ, r)).2.1
      (independentRadiusSecondMetricTriple (θ, r)).2.2 =
        r ^ 2 * (independentRadiusSecondSpectral (θ, r)).1) :
    _root_.DFP.TwoLeg.Mixed.mixedIndependentRawFrameAngleSlopeAlongInput θ r =
      canonicalFrameSlope θ r := by
  have hmatrix := mixedIndependentRawFrameAngleMatrix_eq_frameProduct
    θ.1 r (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)
  unfold _root_.DFP.TwoLeg.Mixed.mixedIndependentRawFrameAngleSlopeAlongInput
    _root_.DFP.TwoLeg.Mixed.mixedRawFrameAngleSlope
  rw [hmatrix]
  have hratio := Matrix.mul_entryRatio_of_sign hfirst hsecond
  rw [hratio]
  exact canonicalFrameProduct_entryRatio_eq_canonicalFrameSlope
    θ r h₁ h₂ hlow₁ hlow₂

/-- A pointwise raw-frame slope certificate records both signed frame choices,
nonzero low denominators, and radius-scaled low eigenvalues for comparison with
`canonicalFrameSlope`. -/
structure RawFrameSlopeData
    (θ : ℝ × ℝ × ℝ) (r : ℝ) : Prop where
  firstFrame :
    mixedIndependentRawFirstFrame θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
        canonicalFirstFrame θ r ∨
    mixedIndependentRawFirstFrame θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
        -canonicalFirstFrame θ r
  secondFrame :
    mixedIndependentRawSecondFrame θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
        canonicalSecondFrame θ r ∨
    mixedIndependentRawSecondFrame θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
        -canonicalSecondFrame θ r
  firstLowDenom :
    RealSymmetric2.lowDenom
      (independentRadiusFirstMetricTriple (θ, r)).1
      (independentRadiusFirstMetricTriple (θ, r)).2.1
      (independentRadiusFirstMetricTriple (θ, r)).2.2 ≠ 0
  secondLowDenom :
    RealSymmetric2.lowDenom
      (independentRadiusSecondMetricTriple (θ, r)).1
      (independentRadiusSecondMetricTriple (θ, r)).2.1
      (independentRadiusSecondMetricTriple (θ, r)).2.2 ≠ 0
  firstLow :
    RealSymmetric2.low
      (independentRadiusFirstMetricTriple (θ, r)).1
      (independentRadiusFirstMetricTriple (θ, r)).2.1
      (independentRadiusFirstMetricTriple (θ, r)).2.2 =
      r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1
  secondLow :
    RealSymmetric2.low
      (independentRadiusSecondMetricTriple (θ, r)).1
      (independentRadiusSecondMetricTriple (θ, r)).2.1
      (independentRadiusSecondMetricTriple (θ, r)).2.2 =
      r ^ 2 * (independentRadiusSecondSpectral (θ, r)).1

/-- A predicate-indexed raw-frame package supplies
the same pointwise certificate on every point of the domain. -/
abbrev RawFrameSlopeDataOn
    (D : (ℝ × ℝ × ℝ) → ℝ → Prop) : Prop :=
  ∀ θ r, D θ r → RawFrameSlopeData θ r

/- The projection-domain calculation fixes the first leg completely.  Keeping
   this interface separate isolates the second-leg frame and denominator data. -/

/-- The punctured projection domain supplies
the first low-denominator and low-eigenvalue data. -/
theorem rawFirstLowData_of_projectionDomain
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hdomain : mixedRawProjectionDomain θ r) :
    RealSymmetric2.lowDenom
        (independentRadiusFirstMetricTriple (θ, r)).1
        (independentRadiusFirstMetricTriple (θ, r)).2.1
        (independentRadiusFirstMetricTriple (θ, r)).2.2 ≠ 0 ∧
      RealSymmetric2.low
        (independentRadiusFirstMetricTriple (θ, r)).1
        (independentRadiusFirstMetricTriple (θ, r)).2.1
        (independentRadiusFirstMetricTriple (θ, r)).2.2 =
        r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1 := by
  rcases hdomain with ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
  let p : ℝ := (input θ r).2.1
  let h : ℝ := (input θ r).2.2
  let t := independentFirstResiduals θ.1 r p h
  have hspectral : independentRadiusFirstSpectral (θ, r) =
      independentFirstSpectralFactors θ.1 r p h := by
    rfl
  have hgradientFactors : independentRadiusFirstGradient (θ, r) =
      independentFirstGradientFactors θ.1 r p h := by
    rfl
  have hdenom : RealSymmetric2.lowDenom
      (r ^ 2 * t.1) (r * t.2.1) t.2.2 ≠ 0 := by
    intro hz
    apply hQ
    rw [hgradientFactors]
    unfold independentFirstGradientFactors
    dsimp only
    rw [hz]
    simp
  have hhigh : RealSymmetric2.high
      (r ^ 2 * t.1) (r * t.2.1) t.2.2 ≠ 0 := by
    have hpos : 0 < RealSymmetric2.high
        (r ^ 2 * t.1) (r * t.2.1) t.2.2 := by
      simpa [hspectral, independentFirstSpectralFactors, t] using hH
    exact ne_of_gt hpos
  have hlow : RealSymmetric2.low
      (r ^ 2 * t.1) (r * t.2.1) t.2.2 =
      r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1 := by
    rw [low_eq_radiusSq_mul_detFactor r t.1 t.2.1 t.2.2 hhigh]
    simp [hspectral, independentFirstSpectralFactors, t]
  constructor
  · simpa [independentRadiusFirstMetricTriple, independentRadiusFirstResiduals,
      input, p, h, t] using hdenom
  · simpa [independentRadiusFirstMetricTriple, independentRadiusFirstResiduals,
      input, p, h, t, hspectral] using hlow

/-- The punctured projection domain supplies the
first signed-frame choice and the first low-eigenvalue normalization. -/
theorem rawFirstFrameData_of_projectionDomain
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hdomain : mixedRawProjectionDomain θ r) :
    (mixedIndependentRawFirstFrame θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
        canonicalFirstFrame θ r ∨
      mixedIndependentRawFirstFrame θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
        -canonicalFirstFrame θ r) ∧
      RealSymmetric2.lowDenom
        (independentRadiusFirstMetricTriple (θ, r)).1
        (independentRadiusFirstMetricTriple (θ, r)).2.1
        (independentRadiusFirstMetricTriple (θ, r)).2.2 ≠ 0 ∧
      RealSymmetric2.low
        (independentRadiusFirstMetricTriple (θ, r)).1
        (independentRadiusFirstMetricTriple (θ, r)).2.1
        (independentRadiusFirstMetricTriple (θ, r)).2.2 =
        r ^ 2 * (independentRadiusFirstSpectral (θ, r)).1 := by
  have hfirst := mixedRawFirstCanonicalFrameData θ r hdomain
  have hlowData := rawFirstLowData_of_projectionDomain θ r hdomain
  dsimp only at hfirst
  rcases hfirst with ⟨hframe, _, _⟩ | ⟨hframe, _, _⟩
  · have hframe' :
        mixedIndependentRawFirstFrame θ.1 r
            (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          canonicalFirstFrame θ r := by
      simpa [mixedIndependentRawFirstFrame, canonicalFirstFrame, input] using hframe
    exact ⟨Or.inl hframe', hlowData⟩
  · have hframe' :
        mixedIndependentRawFirstFrame θ.1 r
            (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          -canonicalFirstFrame θ r := by
      simpa [mixedIndependentRawFirstFrame, canonicalFirstFrame, input] using hframe
    exact ⟨Or.inr hframe', hlowData⟩

/- The second leg has the same determinant identity as the first leg, with positivity of the first
   gradient coordinate and nonvanishing of the high eigenvalue as the hypotheses
   for the second low-denominator and eigenvalue formulas. -/

/-- Positive projection-domain data make the
second-leg high eigenvalue nonzero, so it need not be repeated as a separate
hypothesis. -/
theorem rawSecondHigh_ne_zero_of_projectionDomain
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hdomain : mixedRawProjectionDomain θ r) :
    RealSymmetric2.high
      (independentRadiusSecondMetricTriple (θ, r)).1
      (independentRadiusSecondMetricTriple (θ, r)).2.1
      (independentRadiusSecondMetricTriple (θ, r)).2.2 ≠ 0 := by
  have hfirst := mixedRawFirstCanonicalFrameData θ r hdomain
  dsimp only at hfirst
  rcases hdomain with ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
  have hcontrols := independentRadiusControlMatricesPosDef θ.1 hθ
  let L := (independentRadiusFirstSpectral (θ, r)).1
  let H := (independentRadiusFirstSpectral (θ, r)).2
  let Q := (independentRadiusFirstGradient (θ, r)).1
  let U := (independentRadiusFirstGradient (θ, r)).2
  have hmetricSecond : CenterRaw.secondMetric θ.1 (input θ r) =
      Matrix.diagonal ![r ^ 2 * L, H] := by
    rcases hfirst with ⟨hframeFirst, hdiagFirst, _⟩ |
      ⟨hframeFirst, hdiagFirst, _⟩
    · simpa [CenterRaw.secondMetric, L, H, hframeFirst] using hdiagFirst
    · simpa [CenterRaw.secondMetric, L, H, hframeFirst] using hdiagFirst
  have hdiagSecond : (Matrix.diagonal ![r ^ 2 * L, H] :
      Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact mul_pos (sq_pos_of_ne_zero hr) hL
    · exact hH
  have hgradientCanonicalNonzero :
      (![Q, r * U] : Fin 2 → ℝ) ≠ 0 := by
    intro hzero
    have hzeroFirst := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hzero
    apply hQ
    simpa [Q] using hzeroFirst
  have hgradientSecondNonzero :
      ((1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ) ≠ 0 := by
    simpa using hgradientCanonicalNonzero
  have hrawPos := independentRawStep_metric_posDef
    (Matrix.diagonal ![r ^ 2 * L, H]) (![Q, r * U] : Fin 2 → ℝ)
    (TwoPhaseControls.second θ.1) hdiagSecond hcontrols.2
    (TwoPhaseControls.tau_pos θ.1 1) hgradientCanonicalNonzero
  let M₂ := independentSecondMetric θ.1 r L H Q U
  have hsecondRaw := independentRawStep_second_eq θ.1 r L H Q U 1
    hdiagSecond hcontrols.2 (TwoPhaseControls.tau_pos θ.1 1)
    hgradientSecondNonzero hr
  have hsecondRawCanonical :
      independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
          (![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1) =
        (M₂, independentSecondGradient θ.1 r L H Q U) := by
    simpa [M₂] using hsecondRaw
  have hmetricRaw :
      (independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
        (![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1)).1 = M₂ := by
    simpa using congrArg Prod.fst hsecondRawCanonical
  have hM₂pos : M₂.PosDef := by
    rw [← hmetricRaw]
    exact hrawPos
  have hM₂matrix : M₂ = RealSymmetric2.matrix
      (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
      (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
      (independentSecondResiduals θ.1 r L H Q U).2.2 := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  have hhighPos : 0 < RealSymmetric2.high
      (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
      (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
      (independentSecondResiduals θ.1 r L H Q U).2.2 := by
    apply realSymmetric2_high_pos_of_posDef
    rw [← hM₂matrix]
    simpa [M₂, independentSecondMetric]
  have hhigh : RealSymmetric2.high
      (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
      (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
      (independentSecondResiduals θ.1 r L H Q U).2.2 ≠ 0 :=
    ne_of_gt hhighPos
  simpa [independentRadiusSecondMetricTriple_eq, L, H, Q, U] using hhigh

/-- The projection-domain identities determine
the second raw frame up to the canonical global sign. -/
theorem rawSecondFrame_of_projectionDomain
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hdomain : mixedRawProjectionDomain θ r) :
    mixedIndependentRawSecondFrame θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
        canonicalSecondFrame θ r ∨
      mixedIndependentRawSecondFrame θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
        -canonicalSecondFrame θ r := by
  have hfirst := mixedRawFirstCanonicalFrameData θ r hdomain
  dsimp only at hfirst
  rcases hdomain with ⟨hr, hθ, hp, hh, hL, hH, hQ⟩
  have hcontrols := independentRadiusControlMatricesPosDef θ.1 hθ
  let L := (independentRadiusFirstSpectral (θ, r)).1
  let H := (independentRadiusFirstSpectral (θ, r)).2
  let Q := (independentRadiusFirstGradient (θ, r)).1
  let U := (independentRadiusFirstGradient (θ, r)).2
  rcases hfirst with ⟨hframeFirst, hdiagFirst, hgradFirst⟩ |
    ⟨hframeFirst, hdiagFirst, hgradFirst⟩
  · have hmetricSecond : CenterRaw.secondMetric θ.1 (input θ r) =
        Matrix.diagonal ![r ^ 2 * L, H] := by
      simpa [CenterRaw.secondMetric, L, H, hframeFirst] using hdiagFirst
    have hgradientSecond : CenterRaw.secondGradient θ.1 (input θ r) =
        (1 : ℝ) • ![Q, r * U] := by
      simpa [CenterRaw.secondGradient, Q, U, hframeFirst] using hgradFirst
    have hdiagSecond : (Matrix.diagonal ![r ^ 2 * L, H] :
        Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
      apply Matrix.PosDef.diagonal
      intro i
      fin_cases i
      · exact mul_pos (sq_pos_of_ne_zero hr) hL
      · exact hH
    have hgradientCanonicalNonzero :
        (![Q, r * U] : Fin 2 → ℝ) ≠ 0 := by
      intro hzero
      have hzeroFirst := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hzero
      apply hQ
      simpa [Q] using hzeroFirst
    have hgradientSecondNonzero :
        ((1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ) ≠ 0 := by
      simpa using hgradientCanonicalNonzero
    have hsecondRaw := independentRawStep_second_eq θ.1 r L H Q U 1
      hdiagSecond hcontrols.2 (TwoPhaseControls.tau_pos θ.1 1)
      hgradientSecondNonzero hr
    let M₂ := independentSecondMetric θ.1 r L H Q U
    let v₂ := independentSecondGradient θ.1 r L H Q U
    have hsecondRawCanonical :
        independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
            (![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1) =
          (M₂, v₂) := by
      simpa [M₂, v₂] using hsecondRaw
    have hM₂pos : M₂.PosDef := by
      have hrawPos := independentRawStep_metric_posDef
        (Matrix.diagonal ![r ^ 2 * L, H]) (![Q, r * U] : Fin 2 → ℝ)
        (TwoPhaseControls.second θ.1) hdiagSecond hcontrols.2
        (TwoPhaseControls.tau_pos θ.1 1) hgradientCanonicalNonzero
      have hmetricRaw :
          (independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
            (![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1)).1 = M₂ := by
        simpa using congrArg Prod.fst hsecondRawCanonical
      rw [← hmetricRaw]
      exact hrawPos
    have hM₂matrix : M₂ = RealSymmetric2.matrix
        (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
        (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
        (independentSecondResiduals θ.1 r L H Q U).2.2 := by
      ext i j
      fin_cases i
      · fin_cases j
        · rfl
        · rfl
      · fin_cases j
        · rfl
        · rfl
    have hhighSecondPos : 0 < RealSymmetric2.high
        (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
        (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
        (independentSecondResiduals θ.1 r L H Q U).2.2 := by
      apply realSymmetric2_high_pos_of_posDef
      rw [← hM₂matrix]
      simpa [M₂, independentSecondMetric]
    have hhighSecond : RealSymmetric2.high
        (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
        (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
        (independentSecondResiduals θ.1 r L H Q U).2.2 ≠ 0 :=
      ne_of_gt hhighSecondPos
    have hspectralSecond : independentRadiusSecondSpectral (θ, r) =
        independentSecondSpectralFactors θ.1 r L H Q U := by
      rfl
    have hlowSecond := low_eq_radiusSq_mul_detFactor r
      (independentSecondResiduals θ.1 r L H Q U).1
      (independentSecondResiduals θ.1 r L H Q U).2.1
      (independentSecondResiduals θ.1 r L H Q U).2.2 hhighSecond
    have hlowSecond' : RealSymmetric2.low
        (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
        (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
        (independentSecondResiduals θ.1 r L H Q U).2.2 =
        r ^ 2 * (independentRadiusSecondSpectral (θ, r)).1 := by
      rw [hlowSecond]
      simp [hspectralSecond, independentSecondSpectralFactors]
    have hsecondFrame := orientedEigenframe_eq_fixed_or_neg
      (M₂ 0 0) (M₂ 0 1) (M₂ 1 1) (WithLp.toLp 2 v₂)
    have hrawMetric :
        (CenterRaw.secondStep θ.1 (input θ r)).1 =
          (independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
            (![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1)).1 := by
      simpa [CenterRaw.secondStep, hmetricSecond, hgradientSecond] using
        mixedRawObservableStep_metric_eq
          (Matrix.diagonal ![r ^ 2 * L, H]) (![Q, r * U] : Fin 2 → ℝ)
          (TwoPhaseControls.second θ.1)
    have hrawGradient :
        (CenterRaw.secondStep θ.1 (input θ r)).2.1 =
          (independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
            (![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1)).2 := by
      simpa [CenterRaw.secondStep, hmetricSecond, hgradientSecond] using
        mixedRawObservableStep_gradient_eq
          (Matrix.diagonal ![r ^ 2 * L, H]) (![Q, r * U] : Fin 2 → ℝ)
          (TwoPhaseControls.second θ.1)
    have hinput : input θ r =
        (r, 2 + θ.2.1 * θ.1 * r, 1 + θ.2.2 * θ.1 * r) := by
      exact input_apply θ.1 θ.2.1 θ.2.2 r
    have hrawFrame :
        mixedIndependentRawSecondFrame θ.1 r
            (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          OrientedEigenframe.frame (M₂ 0 0) (M₂ 0 1) (M₂ 1 1)
            (WithLp.toLp 2 v₂) := by
      unfold mixedIndependentRawSecondFrame
      dsimp only
      rw [← hinput, hrawMetric, hrawGradient, hsecondRawCanonical]
    rcases hsecondFrame with hsecondFrame | hsecondFrame
    · left
      rw [hrawFrame]
      simpa [M₂, v₂,
        canonicalSecondFrame, independentRadiusSecondMetricTriple_eq,
        independentSecondMetric, hlowSecond', hspectralSecond,
        independentSecondSpectralFactors] using hsecondFrame
    · right
      rw [hrawFrame]
      simpa [M₂, v₂,
        canonicalSecondFrame, independentRadiusSecondMetricTriple_eq,
        independentSecondMetric, hlowSecond', hspectralSecond,
        independentSecondSpectralFactors] using hsecondFrame
  · have hmetricSecond : CenterRaw.secondMetric θ.1 (input θ r) =
        Matrix.diagonal ![r ^ 2 * L, H] := by
      simpa [CenterRaw.secondMetric, L, H, hframeFirst] using hdiagFirst
    have hgradientSecond : CenterRaw.secondGradient θ.1 (input θ r) =
        (-1 : ℝ) • ![Q, r * U] := by
      simpa [CenterRaw.secondGradient, Q, U, hframeFirst, neg_smul] using hgradFirst
    have hdiagSecond : (Matrix.diagonal ![r ^ 2 * L, H] :
        Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
      apply Matrix.PosDef.diagonal
      intro i
      fin_cases i
      · exact mul_pos (sq_pos_of_ne_zero hr) hL
      · exact hH
    have hgradientCanonicalNonzero :
        (![Q, r * U] : Fin 2 → ℝ) ≠ 0 := by
      intro hzero
      have hzeroFirst := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hzero
      apply hQ
      simpa [Q] using hzeroFirst
    have hgradientSecondNonzero :
        ((-1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ) ≠ 0 := by
      simpa using hgradientCanonicalNonzero
    have hsecondRaw := independentRawStep_second_eq θ.1 r L H Q U (-1)
      hdiagSecond hcontrols.2 (TwoPhaseControls.tau_pos θ.1 1)
      hgradientSecondNonzero hr
    let M₂ := independentSecondMetric θ.1 r L H Q U
    let v₂ := independentSecondGradient θ.1 r L H Q U
    have hsecondRawCanonical :
        independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
            ((-1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ) (TwoPhaseControls.second θ.1) =
          (M₂, -v₂) := by
      simpa [M₂, v₂] using hsecondRaw
    have hM₂pos : M₂.PosDef := by
      have hrawPos := independentRawStep_metric_posDef
        (Matrix.diagonal ![r ^ 2 * L, H])
        ((-1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ)
        (TwoPhaseControls.second θ.1) hdiagSecond hcontrols.2
        (TwoPhaseControls.tau_pos θ.1 1) hgradientSecondNonzero
      have hmetricRaw :
          (independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
            ((-1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ)
            (TwoPhaseControls.second θ.1)).1 = M₂ := by
        simpa using congrArg Prod.fst hsecondRawCanonical
      rw [← hmetricRaw]
      exact hrawPos
    have hM₂matrix : M₂ = RealSymmetric2.matrix
        (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
        (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
        (independentSecondResiduals θ.1 r L H Q U).2.2 := by
      ext i j
      fin_cases i
      · fin_cases j
        · rfl
        · rfl
      · fin_cases j
        · rfl
        · rfl
    have hhighSecondPos : 0 < RealSymmetric2.high
        (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
        (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
        (independentSecondResiduals θ.1 r L H Q U).2.2 := by
      apply realSymmetric2_high_pos_of_posDef
      rw [← hM₂matrix]
      simpa [M₂, independentSecondMetric]
    have hhighSecond : RealSymmetric2.high
        (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
        (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
        (independentSecondResiduals θ.1 r L H Q U).2.2 ≠ 0 :=
      ne_of_gt hhighSecondPos
    have hspectralSecond : independentRadiusSecondSpectral (θ, r) =
        independentSecondSpectralFactors θ.1 r L H Q U := by
      rfl
    have hlowSecond := low_eq_radiusSq_mul_detFactor r
      (independentSecondResiduals θ.1 r L H Q U).1
      (independentSecondResiduals θ.1 r L H Q U).2.1
      (independentSecondResiduals θ.1 r L H Q U).2.2 hhighSecond
    have hlowSecond' : RealSymmetric2.low
        (r ^ 2 * (independentSecondResiduals θ.1 r L H Q U).1)
        (r * (independentSecondResiduals θ.1 r L H Q U).2.1)
        (independentSecondResiduals θ.1 r L H Q U).2.2 =
        r ^ 2 * (independentRadiusSecondSpectral (θ, r)).1 := by
      rw [hlowSecond]
      simp [hspectralSecond, independentSecondSpectralFactors]
    have hinput : input θ r =
        (r, 2 + θ.2.1 * θ.1 * r, 1 + θ.2.2 * θ.1 * r) := by
      exact input_apply θ.1 θ.2.1 θ.2.2 r
    have hrawMetric :
        (CenterRaw.secondStep θ.1 (input θ r)).1 =
          (independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
            ((-1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ)
              (TwoPhaseControls.second θ.1)).1 := by
      simpa [CenterRaw.secondStep, hmetricSecond, hgradientSecond] using
        mixedRawObservableStep_metric_eq
          (Matrix.diagonal ![r ^ 2 * L, H])
          ((-1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ)
          (TwoPhaseControls.second θ.1)
    have hrawGradient :
        (CenterRaw.secondStep θ.1 (input θ r)).2.1 =
          (independentRawStep (Matrix.diagonal ![r ^ 2 * L, H])
            ((-1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ)
              (TwoPhaseControls.second θ.1)).2 := by
      simpa [CenterRaw.secondStep, hmetricSecond, hgradientSecond] using
        mixedRawObservableStep_gradient_eq
          (Matrix.diagonal ![r ^ 2 * L, H])
          ((-1 : ℝ) • ![Q, r * U] : Fin 2 → ℝ)
          (TwoPhaseControls.second θ.1)
    have hrawFrame :
        mixedIndependentRawSecondFrame θ.1 r
            (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          OrientedEigenframe.frame (M₂ 0 0) (M₂ 0 1) (M₂ 1 1)
            (WithLp.toLp 2 (-v₂)) := by
      unfold mixedIndependentRawSecondFrame
      dsimp only
      rw [← hinput, hrawMetric, hrawGradient, hsecondRawCanonical]
    have hsecondFrame := orientedEigenframe_eq_fixed_or_neg
      (M₂ 0 0) (M₂ 0 1) (M₂ 1 1) (WithLp.toLp 2 (-v₂))
    rcases hsecondFrame with hsecondFrame | hsecondFrame
    · left
      rw [hrawFrame]
      simpa [M₂, v₂,
        canonicalSecondFrame, independentRadiusSecondMetricTriple_eq,
        independentSecondMetric, hlowSecond', hspectralSecond,
        independentSecondSpectralFactors] using hsecondFrame
    · right
      rw [hrawFrame]
      simpa [M₂, v₂,
        canonicalSecondFrame, independentRadiusSecondMetricTriple_eq,
        independentSecondMetric, hlowSecond', hspectralSecond,
        independentSecondSpectralFactors] using hsecondFrame

/-- Positivity of the second-leg gradient and
the nonvanishing high eigenvalue force the second low denominator and its
radius-scaled low-eigenvalue identity. -/
theorem rawSecondLowData_of_high_ne_zero
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hGlo : 0 < (independentRadiusSecondGradient (θ, r)).1)
    (hhigh :
      RealSymmetric2.high
        (independentRadiusSecondMetricTriple (θ, r)).1
        (independentRadiusSecondMetricTriple (θ, r)).2.1
        (independentRadiusSecondMetricTriple (θ, r)).2.2 ≠ 0) :
    RealSymmetric2.lowDenom
        (independentRadiusSecondMetricTriple (θ, r)).1
        (independentRadiusSecondMetricTriple (θ, r)).2.1
        (independentRadiusSecondMetricTriple (θ, r)).2.2 ≠ 0 ∧
      RealSymmetric2.low
        (independentRadiusSecondMetricTriple (θ, r)).1
        (independentRadiusSecondMetricTriple (θ, r)).2.1
        (independentRadiusSecondMetricTriple (θ, r)).2.2 =
        r ^ 2 * (independentRadiusSecondSpectral (θ, r)).1 := by
  let L := (independentRadiusFirstSpectral (θ, r)).1
  let H := (independentRadiusFirstSpectral (θ, r)).2
  let Q := (independentRadiusFirstGradient (θ, r)).1
  let U := (independentRadiusFirstGradient (θ, r)).2
  let t := independentSecondResiduals θ.1 r L H Q U
  have hspectral : independentRadiusSecondSpectral (θ, r) =
      independentSecondSpectralFactors θ.1 r L H Q U := by
    rfl
  have hgradient : independentRadiusSecondGradient (θ, r) =
      independentSecondGradientFactors θ.1 r L H Q U := by
    rfl
  have hdenom : RealSymmetric2.lowDenom
      (r ^ 2 * t.1) (r * t.2.1) t.2.2 ≠ 0 := by
    intro hz
    have hGloEq : (independentRadiusSecondGradient (θ, r)).1 = 0 := by
      rw [hgradient]
      unfold independentSecondGradientFactors
      dsimp only
      rw [hz]
      simp
    exact (ne_of_gt hGlo) hGloEq
  have hhigh' : RealSymmetric2.high
      (r ^ 2 * t.1) (r * t.2.1) t.2.2 ≠ 0 := by
    simpa [independentRadiusSecondMetricTriple_eq,
      t, L, H, Q, U] using hhigh
  have hlow : RealSymmetric2.low
      (r ^ 2 * t.1) (r * t.2.1) t.2.2 =
      r ^ 2 * (independentRadiusSecondSpectral (θ, r)).1 := by
    rw [low_eq_radiusSq_mul_detFactor r t.1 t.2.1 t.2.2 hhigh']
    simp [hspectral, independentSecondSpectralFactors, t]
  constructor
  · simpa [independentRadiusSecondMetricTriple_eq,
      t, L, H, Q, U] using hdenom
  · simpa [independentRadiusSecondMetricTriple_eq,
      t, L, H, Q, U, hspectral] using hlow

/-- The projection domain supplies the first-leg data. The signed second frame,
nonzero second low denominator, and normalized second low eigenvalue complete the slope
certificate. -/
def RawFrameSlopeData.of_projectionDomain
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hdomain : mixedRawProjectionDomain θ r)
    (hsecondFrame :
      mixedIndependentRawSecondFrame θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          canonicalSecondFrame θ r ∨
      mixedIndependentRawSecondFrame θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          -canonicalSecondFrame θ r)
    (hsecondLowDenom :
      RealSymmetric2.lowDenom
        (independentRadiusSecondMetricTriple (θ, r)).1
        (independentRadiusSecondMetricTriple (θ, r)).2.1
        (independentRadiusSecondMetricTriple (θ, r)).2.2 ≠ 0)
    (hsecondLow :
      RealSymmetric2.low
        (independentRadiusSecondMetricTriple (θ, r)).1
        (independentRadiusSecondMetricTriple (θ, r)).2.1
        (independentRadiusSecondMetricTriple (θ, r)).2.2 =
        r ^ 2 * (independentRadiusSecondSpectral (θ, r)).1) :
    RawFrameSlopeData θ r := by
  have hfirst := rawFirstFrameData_of_projectionDomain θ r hdomain
  refine
    { firstFrame := ?_
      secondFrame := hsecondFrame
      firstLowDenom := ?_
      secondLowDenom := hsecondLowDenom
      firstLow := ?_
      secondLow := hsecondLow }
  · exact hfirst.1
  · exact hfirst.2.1
  · exact hfirst.2.2

/-- On the projection domain, the signed second frame, positive low gradient coordinate,
and nonzero high eigenvalue give the raw slope certificate. -/
theorem RawFrameSlopeData.of_projectionDomain_of_high
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hdomain : mixedRawProjectionDomain θ r)
    (hsecondFrame :
      mixedIndependentRawSecondFrame θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          canonicalSecondFrame θ r ∨
      mixedIndependentRawSecondFrame θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
          -canonicalSecondFrame θ r)
    (hGlo : 0 < (independentRadiusSecondGradient (θ, r)).1)
    (hhigh :
      RealSymmetric2.high
        (independentRadiusSecondMetricTriple (θ, r)).1
        (independentRadiusSecondMetricTriple (θ, r)).2.1
        (independentRadiusSecondMetricTriple (θ, r)).2.2 ≠ 0) :
    RawFrameSlopeData θ r := by
  have hsecond := rawSecondLowData_of_high_ne_zero θ r hGlo hhigh
  exact RawFrameSlopeData.of_projectionDomain θ r hdomain hsecondFrame
    hsecond.1 hsecond.2

/-- The projection domain, positivity of the second low gradient coordinate, and
nonvanishing of the second high eigenvalue give the complete raw slope certificate. -/
theorem RawFrameSlopeData.of_projectionDomain_and_high
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hdomain : mixedRawProjectionDomain θ r)
    (hGlo : 0 < (independentRadiusSecondGradient (θ, r)).1)
    (hhigh :
      RealSymmetric2.high
        (independentRadiusSecondMetricTriple (θ, r)).1
        (independentRadiusSecondMetricTriple (θ, r)).2.1
        (independentRadiusSecondMetricTriple (θ, r)).2.2 ≠ 0) :
    RawFrameSlopeData θ r := by
  have hsecondFrame := rawSecondFrame_of_projectionDomain θ r hdomain
  exact RawFrameSlopeData.of_projectionDomain_of_high θ r hdomain
    hsecondFrame hGlo hhigh

/-- On the projection domain, positivity of the second low gradient coordinate
suffices to obtain the complete raw slope certificate. -/
theorem RawFrameSlopeData.of_projectionDomain_and_gradient
    (θ : ℝ × ℝ × ℝ) (r : ℝ)
    (hdomain : mixedRawProjectionDomain θ r)
    (hGlo : 0 < (independentRadiusSecondGradient (θ, r)).1) :
    RawFrameSlopeData θ r := by
  have hhigh := rawSecondHigh_ne_zero_of_projectionDomain θ r hdomain
  exact RawFrameSlopeData.of_projectionDomain_and_high θ r hdomain hGlo hhigh

/-- A domain map into the projection region and
pointwise second-gradient positivity produce a reusable slope certificate family. -/
theorem rawFrameSlopeDataOn_of_projectionDomain
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (hD : ∀ θ r, D θ r → mixedRawProjectionDomain θ r)
    (hGlo : ∀ θ r, D θ r → 0 < (independentRadiusSecondGradient (θ, r)).1) :
    RawFrameSlopeDataOn D := by
  intro θ r hpoint
  exact RawFrameSlopeData.of_projectionDomain_and_gradient θ r
    (hD θ r hpoint) (hGlo θ r hpoint)

/-- A slope certificate transports the raw
relative-frame tangent to the canonical frame-coordinate quotient. -/
theorem RawFrameSlopeData.slope_eq
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (data : RawFrameSlopeData θ r) :
    mixedIndependentRawFrameAngleSlopeAlongInput θ r =
      canonicalFrameSlope θ r := by
  exact rawAngleSlope_eq_canonical_of_signedFrame
    θ r data.firstFrame data.secondFrame data.firstLowDenom data.secondLowDenom
    data.firstLow data.secondLow

/-- The same certificate identifies the raw
frame-angle evaluator with the arctangent of the canonical slope. -/
theorem RawFrameSlopeData.angle_eq
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (data : RawFrameSlopeData θ r) :
    mixedIndependentRawFrameAngle θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
      Real.arctan (canonicalFrameSlope θ r) := by
  rw [mixedIndependentRawFrameAngleAlongInput_eq_arctan_slope]
  rw [data.slope_eq]

/-- A domain certificate gives the canonical slope
at every point where the domain predicate holds. -/
theorem RawFrameSlopeDataOn.slope_eq
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : RawFrameSlopeDataOn D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hD : D θ r) :
    mixedIndependentRawFrameAngleSlopeAlongInput θ r =
      canonicalFrameSlope θ r := by
  exact (data θ r hD).slope_eq

/-- A domain certificate gives the canonical
frame-angle coordinate at every point where the domain predicate holds. -/
theorem RawFrameSlopeDataOn.angle_eq
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : RawFrameSlopeDataOn D)
    {θ : ℝ × ℝ × ℝ} {r : ℝ} (hD : D θ r) :
    mixedIndependentRawFrameAngle θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
      Real.arctan (canonicalFrameSlope θ r) := by
  exact (data θ r hD).angle_eq

/-- The raw frame-angle evaluator and its
canonical arctangent agree at the removable radius. -/
theorem rawFrameAngle_eq_canonical_of_zero
    (θ : ℝ × ℝ × ℝ) :
    mixedIndependentRawFrameAngle θ.1 0 2 1 =
      Real.arctan (canonicalFrameSlope θ 0) := by
  have hangle := mixedIndependentRawFrameAngleAlongInput_eq_arctan_slope θ 0
  rw [mixedIndependentRawFrameAngleSlopeAlongInput_zero] at hangle
  simpa [canonicalFrameSlope_zero] using hangle

/-- A zero-radius or punctured certificate
gives one pointwise raw-to-canonical slope equality. -/
theorem rawFrameSlope_eq_canonical_of_zero_or
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hdata : r = 0 ∨ RawFrameSlopeData θ r) :
    mixedIndependentRawFrameAngleSlopeAlongInput θ r =
      canonicalFrameSlope θ r := by
  rcases hdata with hr | data
  · subst r
    exact mixedIndependentRawFrameAngleSlopeAlongInput_zero_eq_canonicalFrameSlope θ
  · exact data.slope_eq

/-- A zero-radius or punctured certificate
gives one pointwise raw-to-canonical frame-angle equality. -/
theorem rawFrameAngle_eq_canonical_of_zero_or
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hdata : r = 0 ∨ RawFrameSlopeData θ r) :
    mixedIndependentRawFrameAngle θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
      Real.arctan (canonicalFrameSlope θ r) := by
  rcases hdata with hr | data
  · subst r
    simpa only [mul_zero, add_zero] using rawFrameAngle_eq_canonical_of_zero θ
  · exact data.angle_eq

end DFP.TwoLeg.Mixed
