/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Flow/SecondVariationSharp.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import ReasLib.Analysis.FluidMechanics.NavierStokes.ForcedComputation.Flow.VariationBounds
public import ReasLib.Analysis.ODE.Gronwall.Variation
import Batteries.Tactic.Alias

@[expose] public section

namespace OAI.ForcedComputation

alias exp_sub_one_le_mul_exp := _root_.ODE.exp_sub_one_le_mul_exp
alias second_variation_bound_sharp_mul := _root_.ODE.second_variation_bound_sharp_mul

end OAI.ForcedComputation
