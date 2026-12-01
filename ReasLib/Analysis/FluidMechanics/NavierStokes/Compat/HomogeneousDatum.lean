/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/HomogeneousDatum.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Batteries.Tactic.Alias
import ReasLib.Analysis.FluidMechanics.NavierStokes.Stationary.HomogeneousDatum

noncomputable section
namespace OAI.StationaryNS
abbrev Space := _root_.ReasLib.NavierStokes.Stationary.Space
abbrev Field := _root_.ReasLib.NavierStokes.Stationary.Field
alias radiusSq := _root_.ReasLib.NavierStokes.Stationary.radiusSq
alias homogeneousDatum := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum
alias radiusSq_ne_zero := _root_.ReasLib.NavierStokes.Stationary.radiusSq_ne_zero
alias radiusSq_smul := _root_.ReasLib.NavierStokes.Stationary.radiusSq_smul
@[simp] alias homogeneousDatum_zero := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_zero
alias homogeneousDatum_smul := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_smul
alias reflectZ := _root_.ReasLib.NavierStokes.Stationary.reflectZ
@[simp] alias radiusSq_reflectZ := _root_.ReasLib.NavierStokes.Stationary.radiusSq_reflectZ
alias homogeneousDatum_parity := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_parity
alias homogeneousDatum_swirlFree := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_swirlFree
alias homogeneousDatum_contDiffOn := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_contDiffOn
alias drift := _root_.ReasLib.NavierStokes.Stationary.drift
alias homogeneousDatum_euler := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_euler
alias divergence := _root_.ReasLib.NavierStokes.Stationary.divergence
alias homogeneousDatum_divergence := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_divergence
alias axialUnit := _root_.ReasLib.NavierStokes.Stationary.axialUnit
alias AxisymmetricSwirlFree := _root_.ReasLib.NavierStokes.Stationary.AxisymmetricSwirlFree
alias radiusSq_eq_normSq := _root_.ReasLib.NavierStokes.Stationary.radiusSq_eq_normSq
alias homogeneousDatum_vector := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_vector
alias homogeneousDatum_axisymmetricSwirlFree := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_axisymmetricSwirlFree
alias homogeneousDatum_norm := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_norm
alias homogeneousDatum_measurable := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_measurable
alias homogeneousDatum_sq_locallyIntegrable := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_sq_locallyIntegrable
alias homogeneousDatum_memLp_two_on_compact := _root_.ReasLib.NavierStokes.Stationary.homogeneousDatum_memLp_two_on_compact
end OAI.StationaryNS
end
