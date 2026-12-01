/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/StationaryContraction.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Batteries.Tactic.Alias
import ReasLib.Analysis.FluidMechanics.NavierStokes.Stationary.Contraction

noncomputable section
namespace OAI.StationaryNS
alias kappa := _root_.ReasLib.NavierStokes.Stationary.kappa
alias eta := _root_.ReasLib.NavierStokes.Stationary.eta
alias residualBound := _root_.ReasLib.NavierStokes.Stationary.residualBound
alias nonlinearBound := _root_.ReasLib.NavierStokes.Stationary.nonlinearBound
alias correctionRadius := _root_.ReasLib.NavierStokes.Stationary.correctionRadius
alias targetError := _root_.ReasLib.NavierStokes.Stationary.targetError
alias lipschitz_budget := _root_.ReasLib.NavierStokes.Stationary.lipschitz_budget
alias correction_budget := _root_.ReasLib.NavierStokes.Stationary.correction_budget
alias ball_budget := _root_.ReasLib.NavierStokes.Stationary.ball_budget
alias coercivity_budget := _root_.ReasLib.NavierStokes.Stationary.coercivity_budget
alias endpoint_budget := _root_.ReasLib.NavierStokes.Stationary.endpoint_budget
alias matrix_budget := _root_.ReasLib.NavierStokes.Stationary.matrix_budget
alias correctionMap := _root_.ReasLib.NavierStokes.Stationary.correctionMap
alias quadratic_difference := _root_.ReasLib.NavierStokes.Stationary.quadratic_difference
alias quadratic_norm := _root_.ReasLib.NavierStokes.Stationary.quadratic_norm
alias quadratic_lipschitz := _root_.ReasLib.NavierStokes.Stationary.quadratic_lipschitz
alias stationary_contraction := _root_.ReasLib.NavierStokes.Stationary.stationary_contraction
end OAI.StationaryNS
end
