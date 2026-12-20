/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, ReasLib, ReasBook
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import ReasLib.Analysis.Analytic.Parity
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analyticity of the real sinc function

The real sinc function is analytic at zero by factoring the Taylor series of sine.
-/

public section

namespace Real

/-- The real sinc function is analytic at its removable singularity. -/
theorem analyticAt_sinc_zero :
    AnalyticAt ℝ Real.sinc 0 := by
  rw [sinc_eq_dslope]
  exact Real.analyticAt_sin.dslope_same

/-- The power series at zero and the ordinary quotient agree on the punctured line. -/
@[fun_prop]
theorem analyticAt_sinc {x : ℝ} : AnalyticAt ℝ Real.sinc x := by
  by_cases hx : x = 0
  · exact hx.symm ▸ analyticAt_sinc_zero
  exact (Real.analyticAt_sin.div analyticAt_id hx).congr
    ((eventually_ne_nhds hx).mono fun _ hy ↦ (Real.sinc_of_ne_zero hy).symm)

end Real
