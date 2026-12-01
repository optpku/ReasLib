/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Flow/FlowMixedPartials.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import ReasLib.Analysis.Calculus.PartialDeriv.MixedTimeSpace
import Batteries.Tactic.Alias

@[expose] public section

namespace OAI.ForcedComputation.Flow

alias spaceDerivative_eq := _root_.ReasLib.TimeSpace.spaceDerivative_eq
alias timeDerivative_eq := _root_.ReasLib.TimeSpace.timeDerivative_eq
alias spaceDerivative_smooth := _root_.ReasLib.TimeSpace.spaceDerivative_smooth
alias time_space_commute := _root_.ReasLib.TimeSpace.time_space_commute

end OAI.ForcedComputation.Flow
