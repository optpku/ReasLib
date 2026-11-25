module

public import ReasLib.Analysis.Calculus.Gradient.Hessian

public section

noncomputable section

namespace Newton

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Newton quadratic model of `J` at the current iterate `f_v`, viewed as a
function `H → ℝ` in the step `s` from `f_v`. -/
@[expose]
def quadraticModel (J : H → ℝ) (f_v : H) : H → ℝ :=
  fun s ↦ J f_v + inner ℝ (gradient J f_v) s + (1 / 2 : ℝ) * inner ℝ (hessian J f_v s) s

/-- Evaluating the Newton quadratic model at step `s` adds the objective value at
`f_v`, the gradient paired with `s`, and half the Hessian quadratic form on `s`. -/
theorem quadraticModel_apply (J : H → ℝ) (f_v s : H) :
    quadraticModel J f_v s =
      J f_v + inner ℝ (gradient J f_v) s + (1 / 2 : ℝ) * inner ℝ (hessian J f_v s) s := by
  -- This is just the defining equation of `quadraticModel`.
  rfl

end Newton
