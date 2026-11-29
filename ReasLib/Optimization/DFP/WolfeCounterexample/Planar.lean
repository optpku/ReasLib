module

public import ReasLib.Optimization.DFP.WolfeCounterexample
import ReasLib.Optimization.DFP.WolfeCounterexample.ParameterizedPlanar
import Mathlib.Tactic.NormNum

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
