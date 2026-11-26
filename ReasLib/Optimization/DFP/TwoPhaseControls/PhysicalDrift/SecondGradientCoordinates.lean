module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm

public section

noncomputable section

open scoped Matrix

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

end DFP.TwoLeg.Mixed
