/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/TailSpaceContinuousAverageJoint.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.TailSpaceConvolveRescale
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.TailSpaceHeatDerivative
import ReasLib.Analysis.FluidMechanics.NavierStokes.JetEvolution

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open HeatKernels SpatialCalculus

theorem continuous_average_joint {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k) :
    Continuous (fun p : ℝ × compatibleJets n a => average k p.1 p.2) :=
  ReasLib.continuous_linearFamily_of_bound (X := ℝ)
    (E := ↥(compatibleJets n a)) (F := ↥(compatibleJets n a))
    (fun s => averageL (n := n) (a := a) hk s)
    (integral_nonneg (fun Y => norm_nonneg (k Y)))
    (fun s J => norm_average_le (n := n) (a := a) hk s J)
    (continuous_average (n := n) (a := a) hk)

theorem heatDerivative_eq_average {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 a) :
    heatDerivative hν ht i J = -(Real.sqrt (2 * ν * t))⁻¹ •
      average (momentKernel i) (-Real.sqrt (2 * ν * t)) J := by
  have hr : 0 < Real.sqrt (2 * ν * t) := Real.sqrt_pos.mpr (by positivity)
  have hc := convolve_rescale (integrable_momentKernel i) hr J
  change average (SpatialCalculus.partialD i (kernel ν t)) (-1) J = _
  rw [partialD_kernel_rescale hν ht]
  simp only [average, mul_smul]
  rw [integral_smul]
  exact congrArg (fun V => -(Real.sqrt (2 * ν * t))⁻¹ • V) hc

end VelocityDetection.TailSpace.Jets
end

end OAI
