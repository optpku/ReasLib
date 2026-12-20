/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/TimeIntegral.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.UniformDerivatives
import ReasLib.Analysis.FluidMechanics.NavierStokes.Duhamel

namespace OAI

noncomputable section
namespace VelocityDetection.TimeIntegral
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {K L : ℝ → ℝ → E}

omit [CompleteSpace E] in
theorem hasDerivAt_parameter (hK : Continuous (uncurry K)) (hL : Continuous (uncurry L))
    (hd : ∀ t r, HasDerivAt (fun s => K s r) (L t r) t) (a b t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..b, K s r) (∫ r in a..b, L t r) t :=
  ReasLib.hasDerivAt_parametricIntervalIntegral hK hL hd a b t

theorem hasDerivAt_diagonal (hK : Continuous (uncurry K)) (hL : Continuous (uncurry L))
    (hd : ∀ t r, HasDerivAt (fun s => K s r) (L t r) t) (a t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..s, K s r)
      ((∫ r in a..t, L t r) + K t t) t :=
  ReasLib.hasDerivAt_variableIntervalIntegral hK hL hd a t

end VelocityDetection.TimeIntegral
end

end OAI
