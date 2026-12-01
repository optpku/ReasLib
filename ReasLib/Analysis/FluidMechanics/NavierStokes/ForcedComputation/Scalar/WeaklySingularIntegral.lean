/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Scalar/WeaklySingularIntegral.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ReasLib.MeasureTheory.Integral.Volterra.InverseSqrt
import Batteries.Tactic.Alias
import Mathlib.Util.TermReduce

@[expose] public section

namespace OAI.ForcedComputation.WeaklySingular

noncomputable def inverseSqrt := delta% @_root_.ReasLib.Volterra.inverseSqrt
alias inverseSqrt_nonneg := _root_.ReasLib.Volterra.inverseSqrt_nonneg
alias inverseSqrt_eq_rpow := _root_.ReasLib.Volterra.inverseSqrt_eq_rpow
alias inverseSqrt_intervalIntegrable := _root_.ReasLib.Volterra.inverseSqrt_intervalIntegrable
alias integral_inverseSqrt := _root_.ReasLib.Volterra.integral_inverseSqrt
alias inverseSqrt_sub_intervalIntegrable := _root_.ReasLib.Volterra.inverseSqrt_sub_intervalIntegrable
alias integral_inverseSqrt_sub := _root_.ReasLib.Volterra.integral_inverseSqrt_sub
alias intervalIntegrable_of_inverseSqrt_bound := _root_.ReasLib.Volterra.intervalIntegrable_of_inverseSqrt_bound
alias norm_integral_le_inverseSqrt := _root_.ReasLib.Volterra.norm_integral_le_inverseSqrt
noncomputable def volterra := delta% @_root_.ReasLib.Volterra.volterra
alias norm_volterra_le := _root_.ReasLib.Volterra.norm_volterra_le

end OAI.ForcedComputation.WeaklySingular
