/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/TailSpaceIntegrableKernelValue.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.TailSpaceNormValueLe
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.HeatKernelsNormalEqKernel
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.GaussianMoment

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
open scoped Topology
open SpatialCalculus HeatKernels

theorem integrable_kernel_value {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (J : compatibleJets n a) (X : Coord n) (s : ℝ) :
    Integrable (fun Y => k Y * value J (X + s • Y)) :=
  ReasLib.integrable_mul_affine_comp hk (contDiff_value J).continuous
    (fun Y => norm_value_le J Y) X s

theorem moment_average_eq {a : ℕ} (J : compatibleJets 2 (a + 1)) (s : ℝ) (i : Fin 2) :
    average (momentKernel i) s (restrict (Nat.le_succ a) J) =
      s • average (normal 2) s (differentiate i J) :=
  by
    apply value_injective
    ext X
    simp only [value_average (integrable_momentKernel i), restrict_value, value_smul,
      Pi.smul_apply, smul_eq_mul, value_average (integrable_normal 2)]
    apply ReasLib.integral_momentKernel_mul
      (((contDiff_value J).differentiable (by simp)).comp
        ((differentiable_const X).add (differentiable_id.const_smul s)))
      (partialD_scaled_value J X s i)
      (integrable_kernel_value (integrable_momentKernel i) J X s)
      (integrable_kernel_value (integrable_normal 2) J X s)
      (integrable_kernel_value (integrable_normal 2) (differentiate i J) X s)

end VelocityDetection.TailSpace.Jets
end

end OAI
