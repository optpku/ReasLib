/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondGradientGermTransport
import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm

/-!
# Second gradient coordinates in the low eigenframe

In the fixed low-eigenvector frame, the normalized second gradient has coordinates
given by the low gradient factor and the radius times the high gradient factor.
A simultaneous sign change of the frame and fixed-frame coordinates preserves
the positive low coordinate in the oriented frame.

A pathwise signed-frame certificate uses this identity to compare the physical
amplitude ratio with the low gradient factor near zero radius. The comparison
transfers its quadratic radius expansion to the amplitude ratio, with constant
coefficient one and linear coefficient zero.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace DFP.TwoLeg.Mixed

/-- The fixed low-eigenvector frame of the scaled second residual matrix gives the normalized
second gradient coordinates as its low factor and its high factor multiplied by the radius. -/
theorem secondGradient_fixedFrame
    (b r L H Q U : ℝ) :
    (EuclideanPlane.frame
      (RealSymmetric2.lowVector
        (r ^ 2 * (independentSecondResiduals b r L H Q U).1)
        (r * (independentSecondResiduals b r L H Q U).2.1)
        (independentSecondResiduals b r L H Q U).2.2)).transpose.mulVec
      (independentSecondGradient b r L H Q U) =
      ![(independentSecondGradientFactors b r L H Q U).1,
        r * (independentSecondGradientFactors b r L H Q U).2] := by
  unfold independentSecondGradient
  dsimp only
  rw [lowFrame_transpose_mulVec]
  ext i
  fin_cases i
  · simp [independentSecondGradientFactors]
    ring
  · simp [independentSecondGradientFactors]
    ring

/-- Along the mixed independent-radius path, the second normalized gradient has fixed-frame
coordinates `(Gₗ, r * Gₕ)`, where `Gₗ` and `Gₕ` are the path gradient factors. -/
theorem radiusSecondGradient_fixedFrame
    (θ : ℝ × ℝ × ℝ) (r : ℝ) :
    (EuclideanPlane.frame
      (RealSymmetric2.lowVector
        (r ^ 2 * (independentSecondResiduals θ.1 r
          (independentRadiusFirstSpectral (θ, r)).1
          (independentRadiusFirstSpectral (θ, r)).2
          (independentRadiusFirstGradient (θ, r)).1
          (independentRadiusFirstGradient (θ, r)).2).1)
        (r * (independentSecondResiduals θ.1 r
          (independentRadiusFirstSpectral (θ, r)).1
          (independentRadiusFirstSpectral (θ, r)).2
          (independentRadiusFirstGradient (θ, r)).1
          (independentRadiusFirstGradient (θ, r)).2).2.1)
        (independentSecondResiduals θ.1 r
          (independentRadiusFirstSpectral (θ, r)).1
          (independentRadiusFirstSpectral (θ, r)).2
          (independentRadiusFirstGradient (θ, r)).1
          (independentRadiusFirstGradient (θ, r)).2).2.2)).transpose.mulVec
      (independentSecondGradient θ.1 r
        (independentRadiusFirstSpectral (θ, r)).1
        (independentRadiusFirstSpectral (θ, r)).2
        (independentRadiusFirstGradient (θ, r)).1
        (independentRadiusFirstGradient (θ, r)).2) =
      ![(independentRadiusSecondGradient (θ, r)).1,
        r * (independentRadiusSecondGradient (θ, r)).2] := by
  simpa only [independentRadiusSecondGradient] using
    secondGradient_fixedFrame θ.1 r
      (independentRadiusFirstSpectral (θ, r)).1
      (independentRadiusFirstSpectral (θ, r)).2
      (independentRadiusFirstGradient (θ, r)).1
      (independentRadiusFirstGradient (θ, r)).2

/-- If a planar frame is the fixed low-eigenvector frame or its negative, and the fixed-frame
coordinates of the vector carry the corresponding sign of `![q, u]`, then the low coordinate
in the signed frame is `q`. -/
theorem orientedLowCoordinate_eq_of_signedFrameCertificate
    (a b d q u : ℝ) (v : Fin 2 → ℝ)
    (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hcertificate :
      (F = EuclideanPlane.frame (RealSymmetric2.lowVector a b d) ∧
        (EuclideanPlane.frame (RealSymmetric2.lowVector a b d)).transpose.mulVec v =
          ![q, u]) ∨
      (F = -EuclideanPlane.frame (RealSymmetric2.lowVector a b d) ∧
        (EuclideanPlane.frame (RealSymmetric2.lowVector a b d)).transpose.mulVec v =
          -![q, u])) :
    F.transpose.mulVec v 0 = q := by
  rcases hcertificate with ⟨hF, hcoords⟩ | ⟨hF, hcoords⟩
  · rw [hF]
    have hzero := congrArg (fun w : Fin 2 → ℝ ↦ w 0) hcoords
    simpa using hzero
  · rw [hF, Matrix.transpose_neg, Matrix.neg_mulVec, hcoords]
    simp

/-- If the fixed low-eigenframe coordinates of a vector are `![q, u]` with `0 < q`,
the first coordinate in the low eigenframe oriented by that vector is also `q`. -/
theorem orientedEigenframe_lowCoordinate_eq_of_positive_coordinate
    (a b d q u : ℝ) (v : Fin 2 → ℝ)
    (hcoords :
      (EuclideanPlane.frame (RealSymmetric2.lowVector a b d)).transpose.mulVec v =
        ![q, u]) (hq : 0 < q) :
    (OrientedEigenframe.frame a b d (WithLp.toLp 2 v)).transpose.mulVec v 0 = q := by
  have hframe := OrientedEigenframe.frame_eq_of_pos_coord a b d q u v hcoords hq
  rw [hframe]
  exact congrArg (fun w : Fin 2 → ℝ ↦ w 0) hcoords

/-- The physical amplitude ratio equals the low independent-radius second-gradient factor
when its raw value is the low coordinate in the eigenframe oriented by `v`, the fixed
low-eigenvector frame and its coordinates have the corresponding signs, and the positive
low coordinate `q` equals that factor. -/
theorem physicalAmplitude_eq_secondGradientLow_of_signedFrame
    (θ : ℝ × ℝ × ℝ) (r a b d q u : ℝ)
    (rawAmplitude : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hraw :
      (observableMap θ.1 (input θ r)).amplitudeRatio = rawAmplitude)
    (hrawCoordinate : rawAmplitude = F.transpose.mulVec v 0)
    (hFOriented : F = OrientedEigenframe.frame a b d (WithLp.toLp 2 v))
    (hsigned :
      (F = EuclideanPlane.frame (RealSymmetric2.lowVector a b d) ∧
        (EuclideanPlane.frame (RealSymmetric2.lowVector a b d)).transpose.mulVec v =
          ![q, u]) ∨
      (F = -EuclideanPlane.frame (RealSymmetric2.lowVector a b d) ∧
        (EuclideanPlane.frame (RealSymmetric2.lowVector a b d)).transpose.mulVec v =
          -![q, u]))
    (hq : 0 < q)
    (hqtarget : q = (independentRadiusSecondGradient (θ, r)).1) :
    (observableMap θ.1 (input θ r)).amplitudeRatio =
      (independentRadiusSecondGradient (θ, r)).1 := by
  have hcoordinate : F.transpose.mulVec v 0 = q := by
    rcases hsigned with hpositive | hnegative
    · have hbridge := orientedEigenframe_lowCoordinate_eq_of_positive_coordinate
        a b d q u v hpositive.2 hq
      rw [hFOriented]
      exact hbridge
    · exact orientedLowCoordinate_eq_of_signedFrameCertificate
        a b d q u v F (Or.inr hnegative)
  calc
    (observableMap θ.1 (input θ r)).amplitudeRatio = rawAmplitude := hraw
    _ = F.transpose.mulVec v 0 := hrawCoordinate
    _ = q := hcoordinate
    _ = (independentRadiusSecondGradient (θ, r)).1 := hqtarget

/-- A pathwise certificate packages the raw amplitude, oriented frame, vector, metric
entries and canonical coordinates. Near each parameter paired with radius zero,
the physical amplitude is the low coordinate in the oriented frame, the fixed frame
and its coordinates carry matching signs, and the positive low coordinate equals
the low independent-radius second-gradient factor. -/
structure PhysicalAmplitudeFramePathCertificate
    (K : Set (ℝ × ℝ × ℝ)) where
  rawAmplitude : (ℝ × ℝ × ℝ) × ℝ → ℝ
  frame : (ℝ × ℝ × ℝ) × ℝ → Matrix (Fin 2) (Fin 2) ℝ
  vector : (ℝ × ℝ × ℝ) × ℝ → Fin 2 → ℝ
  metricA : (ℝ × ℝ × ℝ) × ℝ → ℝ
  metricB : (ℝ × ℝ × ℝ) × ℝ → ℝ
  metricD : (ℝ × ℝ × ℝ) × ℝ → ℝ
  coordinateQ : (ℝ × ℝ × ℝ) × ℝ → ℝ
  coordinateU : (ℝ × ℝ × ℝ) × ℝ → ℝ
  eventual : ∀ θ, θ ∈ K → ∀ᶠ z in 𝓝 (θ, 0),
    (observableMap z.1.1 (input z.1 z.2)).amplitudeRatio = rawAmplitude z ∧
      rawAmplitude z = (frame z).transpose.mulVec (vector z) 0 ∧
      frame z = OrientedEigenframe.frame (metricA z) (metricB z) (metricD z)
        (WithLp.toLp 2 (vector z)) ∧
      ((frame z = EuclideanPlane.frame
          (RealSymmetric2.lowVector (metricA z) (metricB z) (metricD z)) ∧
          (EuclideanPlane.frame
            (RealSymmetric2.lowVector (metricA z) (metricB z) (metricD z))).transpose.mulVec
            (vector z) = ![coordinateQ z, coordinateU z]) ∨
        (frame z = -EuclideanPlane.frame
          (RealSymmetric2.lowVector (metricA z) (metricB z) (metricD z)) ∧
          (EuclideanPlane.frame
            (RealSymmetric2.lowVector (metricA z) (metricB z) (metricD z))).transpose.mulVec
            (vector z) = -![coordinateQ z, coordinateU z])) ∧
      0 < coordinateQ z ∧
      coordinateQ z = (independentRadiusSecondGradient (z.1, z.2)).1

/-- Restrict a pathwise amplitude frame certificate to a subset of its parameter set.
The frame, vector, and scalar data are preserved, and the same eventual law holds at
each parameter in the smaller set. -/
def PhysicalAmplitudeFramePathCertificate.restrict {K L : Set (ℝ × ℝ × ℝ)}
    (certificate : PhysicalAmplitudeFramePathCertificate K) (hLK : L ⊆ K) :
    PhysicalAmplitudeFramePathCertificate L where
  rawAmplitude := certificate.rawAmplitude
  frame := certificate.frame
  vector := certificate.vector
  metricA := certificate.metricA
  metricB := certificate.metricB
  metricD := certificate.metricD
  coordinateQ := certificate.coordinateQ
  coordinateU := certificate.coordinateU
  eventual := fun θ hθ => certificate.eventual θ (hLK hθ)

/-- A pathwise amplitude frame certificate gives eventual equality between the
physical amplitude ratio and the low normalized second-gradient coordinate in the
joint parameter-radius neighborhood of `(θ, 0)` for every `θ ∈ K`. -/
theorem PhysicalAmplitudeFramePathCertificate.uncurry_eventuallyEq_secondGradientLow
    {K : Set (ℝ × ℝ × ℝ)}
    (certificate : PhysicalAmplitudeFramePathCertificate K) :
    ∀ θ, θ ∈ K →
      Function.uncurry
          (fun η r ↦ (observableMap η.1 (input η r)).amplitudeRatio) =ᶠ[𝓝 (θ, 0)]
        Function.uncurry
          (fun η r ↦ (independentRadiusSecondGradient (η, r)).1) := by
  intro θ hθ
  filter_upwards [certificate.eventual θ hθ] with z hz
  rcases hz with ⟨hraw, hcoordinate, hframe, hsigned, hq, hqtarget⟩
  simpa only [Function.uncurry] using
    (physicalAmplitude_eq_secondGradientLow_of_signedFrame
      z.1 z.2 (certificate.metricA z) (certificate.metricB z) (certificate.metricD z)
      (certificate.coordinateQ z) (certificate.coordinateU z)
      (certificate.rawAmplitude z) (certificate.frame z) (certificate.vector z)
      hraw hcoordinate hframe hsigned hq hqtarget)

/-- A pathwise signed-frame certificate on `K` gives the physical amplitude ratio
along the canonical input its three-term independent-radius quadratic germ, with constant
coefficient one, linear coefficient zero, and the explicit quadratic coefficient below. -/
theorem PhysicalAmplitudeFramePathCertificate.truncatedGerm
    {K : Set (ℝ × ℝ × ℝ)}
    (certificate : PhysicalAmplitudeFramePathCertificate K) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio) K 3
      (fun n θ ↦
        (![1, 0,
          (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) := by
  exact truncatedGerm_of_uncurryEq_secondGradientLow
    certificate.uncurry_eventuallyEq_secondGradientLow

end DFP.TwoLeg.Mixed
