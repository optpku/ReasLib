/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Flow/VariationBounds.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib.Analysis.ODE.Gronwall
public import ReasLib.Analysis.ODE.Gronwall.Variation
import Batteries.Tactic.Alias

@[expose] public section

namespace OAI.ForcedComputation

alias first_variation_bound_mul := _root_.ODE.first_variation_bound_mul
alias first_variation_bound := _root_.ODE.first_variation_bound
alias second_variation_bound_mul := _root_.ODE.second_variation_bound_mul
alias second_variation_bound := _root_.ODE.second_variation_bound

end OAI.ForcedComputation
