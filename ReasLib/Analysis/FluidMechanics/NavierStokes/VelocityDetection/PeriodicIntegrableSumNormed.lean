/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/PeriodicIntegrableSumNormed.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib
public import ReasLib.MeasureTheory.Integral.LinearCombination
import Batteries.Tactic.Alias

@[expose] public section

namespace OAI

alias periodic_integrable_sum_normed := _root_.MeasureTheory.integrable_fintype_sum

end OAI
