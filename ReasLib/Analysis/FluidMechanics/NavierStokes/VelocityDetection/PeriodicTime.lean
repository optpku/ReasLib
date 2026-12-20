/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/PeriodicTime.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.PeriodicSpaceOfPeriodicCurve
import ReasLib.Analysis.Calculus.Deriv.SeparatingEvaluations

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem hasDerivAt_of_evaluations {a : ℕ} {F G : ℝ → compatibleJets 2 a}
    (hG : Continuous G)
    (hd : ∀ t X, HasDerivAt (fun s => value (F s) X) (value (G t) X) t) (t : ℝ) :
    HasDerivAt F (G t) t :=
  ReasLib.hasDerivAt_of_separatingEvaluations evaluate value_injective hG hd t

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
