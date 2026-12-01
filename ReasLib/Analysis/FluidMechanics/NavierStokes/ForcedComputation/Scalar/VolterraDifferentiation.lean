/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Scalar/VolterraDifferentiation.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import ReasLib.MeasureTheory.Integral.Volterra.Derivative
import Batteries.Tactic.Alias

@[expose] public section

namespace OAI.ForcedComputation

alias hasDerivAt_shrinking_integral := _root_.intervalIntegral.hasDerivAt_shrinking_integral
alias hasDerivAt_volterra_of_fixed := _root_.intervalIntegral.hasDerivAt_volterra_of_fixed

end OAI.ForcedComputation
