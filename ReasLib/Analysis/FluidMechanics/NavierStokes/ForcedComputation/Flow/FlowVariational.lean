/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Flow/FlowVariational.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import ReasLib.Analysis.Calculus.PartialDeriv.MixedTimeSpace
public import ReasLib.Analysis.ODE.Flow.Variational
import Batteries.Tactic.Alias

@[expose] public section

namespace OAI.ForcedComputation.Flow

alias first_variation := _root_.ODE.Flow.first_variation
alias second_variation := _root_.ODE.Flow.second_variation

end OAI.ForcedComputation.Flow
