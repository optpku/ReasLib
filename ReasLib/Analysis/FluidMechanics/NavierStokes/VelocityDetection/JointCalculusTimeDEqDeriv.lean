/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/JointCalculusTimeDEqDeriv.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.Model
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.UniformDerivatives

namespace OAI

noncomputable section
namespace VelocityDetection.JointCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem timeD_eq_deriv {f : ScalarField 2} {t : ℝ} (ht : 0 ≤ t) (X : Coord 2)
    (hf : DifferentiableAt ℝ (uncurry f) (t, X)) :
    timeD f t X = deriv (fun s => f s X) t := by
  exact (hf.comp t (differentiableAt_id.prodMk (differentiableAt_const X))).derivWithin
    (uniqueDiffOn_Ici 0 t ht)

end VelocityDetection.JointCalculus
end

end OAI
