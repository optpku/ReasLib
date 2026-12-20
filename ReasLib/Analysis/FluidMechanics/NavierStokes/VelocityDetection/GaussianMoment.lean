/-
Source: https://github.com/openai/math
-/

/- Adapted from the Gaussian moment identities for periodic and tail-space jets
in openai/math, revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.Calculus.DirectionalMoment
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.HeatKernelsNormalEqKernel
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.HeatKernelsContDiffKernel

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

/-- A positive rescaling of a kernel can be transferred to the argument of
a Banach-valued function under the integral. -/
theorem integral_rescale_smul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : Coord n → ℝ)
    (u : Coord n → E) {r : ℝ} (hr : 0 < r) :
    (∫ X, rescale k r X • u (-X)) = ∫ Y, k Y • u (-r • Y) := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun X : Coord n => k (r⁻¹ • X) • u (-X)) r (hR := hr.le)
  simp only [Coord, Module.finrank_pi, Fintype.card_fin, inv_smul_smul₀ hr.ne',
    ← neg_smul] at h
  simpa only [rescale, mul_smul, integral_smul] using h.symm

/-- The derivative of the heat kernel acts as a Gaussian first moment at
the corresponding scale. -/
theorem integral_partialD_kernel_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (u : Coord 2 → E) :
    (∫ X, partialD i (kernel ν t) X • u (-X)) =
      -(Real.sqrt (2 * ν * t))⁻¹ •
        ∫ Y, momentKernel i Y • u (-Real.sqrt (2 * ν * t) • Y) := by
  have hr : 0 < Real.sqrt (2 * ν * t) := Real.sqrt_pos.mpr (by positivity)
  rw [partialD_kernel_rescale hν ht]
  simp only [mul_smul, integral_smul, integral_rescale_smul _ _ hr]

end ReasLib
