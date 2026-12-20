/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/SmoothProfilesIntegrableImpulse.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.SmoothProfiles

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothProfiles
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem integrable_impulse (p : Coord 2) (t : ℝ) : Integrable (impulse p t) :=
  (integrable_spatialPulse p).const_mul (pulse t)

end VelocityDetection.SmoothProfiles
end

end OAI
