/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/FiniteRankGap.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Batteries.Tactic.Alias
import ReasLib.Analysis.FluidMechanics.NavierStokes.Stationary.FiniteRankGap

noncomputable section
namespace OAI.StationaryNS
alias momentMatrix := _root_.ReasLib.NavierStokes.Stationary.momentMatrix
alias finite_rank_gap := _root_.ReasLib.NavierStokes.Stationary.finite_rank_gap
alias injective_of_perturbation := _root_.ReasLib.NavierStokes.Stationary.injective_of_perturbation
alias injective_segment := _root_.ReasLib.NavierStokes.Stationary.injective_segment
alias same_sign_endpoints := _root_.ReasLib.NavierStokes.Stationary.same_sign_endpoints
alias determinant_sign_of_perturbation := _root_.ReasLib.NavierStokes.Stationary.determinant_sign_of_perturbation
end OAI.StationaryNS
end
