/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/ObservationMeasurableUpperHalfPlane.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.Observation

namespace OAI

noncomputable section
namespace VelocityDetection.Observation
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem measurable_upperHalfPlane : MeasurableSet upperHalfPlane :=
  isOpen_lt continuous_const (continuous_apply 1) |>.measurableSet

end VelocityDetection.Observation
end

end OAI
