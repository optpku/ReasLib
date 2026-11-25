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

end DFP.TwoLeg.Mixed
