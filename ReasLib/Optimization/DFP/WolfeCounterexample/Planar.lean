/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.WolfeCounterexample
import ReasLib.Optimization.DFP.WolfeCounterexample.ParameterizedPlanar
import Mathlib.Tactic.NormNum

/-!
# A planar weak-Wolfe counterexample for DFP

There is a twice continuously differentiable planar objective whose Hessian lies
between `(1 / 2) I` and `(3 / 2) I` and an inverse-form DFP trajectory with positive
step lengths satisfying weak Wolfe at coefficients `(1 / 4, 3 / 4)`. The gradient
norms along the trajectory converge to a positive limit. The example follows by
specializing the parameterized strong Wolfe construction.
-/

public section

noncomputable section

namespace DFP

/-- A planar inverse-form DFP counterexample with Hessian bounds `(1 / 2)I` and
`(3 / 2)I`, weak Wolfe coefficients `(1 / 4, 3 / 4)`, and gradient norms
converging to a positive limit. -/
abbrev PlanarWeakWolfeCounterexample :=
  DFP.WolfeCounterexample (Fin 2) (1 / 2) (3 / 2) (1 / 4) (3 / 4)

/-- There is a globally `C²` planar objective with Hessian between `(1 / 2)I` and
`(3 / 2)I` and a well-defined positive-step inverse-form DFP trajectory that
satisfies weak Wolfe with coefficients `(1 / 4, 3 / 4)` and along which the
objective's gradient norms converge to a positive limit. -/
theorem existsPlanarWeakWolfeCounterexample :
    Nonempty DFP.PlanarWeakWolfeCounterexample := by
  obtain ⟨counterexample⟩ :=
    DFP.existsPlanarStrongWolfeCounterexample (c₁ := 1 / 4) (c₂ := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨counterexample.toWolfeCounterexample⟩

end DFP
