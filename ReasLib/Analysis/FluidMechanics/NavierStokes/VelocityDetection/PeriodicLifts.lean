/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/PeriodicLifts.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.PeriodicSpace

namespace OAI

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction

abbrev _root_.OAI.ContinuousMap.realLift {n : ℕ}
    (f : VelocityDetection.PeriodicSpace.compatible n) :=
  VelocityDetection.PeriodicSpace.realLift f

end

end OAI
