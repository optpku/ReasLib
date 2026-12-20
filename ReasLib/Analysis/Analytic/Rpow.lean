/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Real powers of positive analytic functions

If a real-valued function on a real normed space is analytic and positive at a
point, raising it to a constant real power preserves analyticity there. Near
the point the power is the exponential of the exponent times the logarithm
of the function.
-/

public section

open Set
open scoped Topology

namespace AnalyticAt

/-- If a real-valued function is analytic and positive at a point, raising it
to any constant real power gives a function analytic at that point. -/
lemma rpow_const_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x : E} (ha : AnalyticAt ℝ u x) (hp : 0 < u x) (weight : ℝ) :
    AnalyticAt ℝ (fun z ↦ u z ^ weight) x := by
  -- On a neighborhood of positivity the power is the exponential of a logarithm.
  have hLog : AnalyticAt ℝ (fun z ↦ Real.log (u z) * weight) x :=
    ((analyticAt_log hp).fun_comp ha).mul (analyticAt_const (v := weight))
  have hExp : AnalyticAt ℝ Real.exp (Real.log (u x) * weight) := analyticAt_rexp
  refine (hExp.comp (f := fun z ↦ Real.log (u z) * weight) hLog).congr ?_
  have hPositive : ∀ᶠ z in 𝓝 x, 0 < u z := ha.continuousAt (Ioi_mem_nhds hp)
  filter_upwards [hPositive] with z hz
  exact (Real.rpow_def_of_pos hz weight).symm

end AnalyticAt
