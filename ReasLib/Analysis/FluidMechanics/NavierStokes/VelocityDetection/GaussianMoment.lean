/- Adapted from the Gaussian moment identities for periodic and tail-space jets
in openai/math, revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.Calculus.DirectionalMoment
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.HeatKernelsNormalEqKernel

/-! # Gaussian first moments against differentiable test functions -/

open Filter MeasureTheory OAI OAI.VelocityDetection
open OAI.VelocityDetection.SpatialCalculus OAI.VelocityDetection.HeatKernels
open scoped ContDiff

namespace ReasLib

/-- Gaussian integration by parts for a test function whose coordinate derivative
is a scalar multiple of another test function. -/
theorem integral_momentKernel_mul {u du : Coord 2 → ℝ} {s : ℝ} {i : Fin 2}
    (hu : Differentiable ℝ u) (hdu : ∀ y, partialD i u y = s * du y)
    (hm : Integrable fun y => momentKernel i y * u y)
    (hn : Integrable fun y => normal 2 y * u y)
    (hd : Integrable fun y => normal 2 y * du y) :
    (∫ y, momentKernel i y * u y) = s * ∫ y, normal 2 y * du y := by
  have hg : Differentiable ℝ (normal 2) := contDiff_normal.differentiable (by simp)
  have hgrad (y : Coord 2) : fderiv ℝ (normal 2) y (Pi.single i 1) = -momentKernel i y := by
    rw [← partialD_eq_fderiv i hg, partialD_normal]
  have htest (y : Coord 2) : fderiv ℝ u y (Pi.single i 1) = s * du y := by
    rw [← partialD_eq_fderiv i hu, hdu]
  exact integral_moment_of_fderiv hg hu hgrad htest hm hn hd

end ReasLib
