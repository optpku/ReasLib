/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian

/-!
# Newton's quadratic model in a real Hilbert space

The model at a base point adds the objective value there to the gradient
paired with the displacement and half the Hessian quadratic form on that
displacement. `Newton.quadraticModel` takes the displacement as input.
`secondOrderTaylorModelAt` evaluates the same model at a trial point by
subtracting the base point.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 1
-/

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

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The second-order Taylor model of a real-valued function `f` on a real Hilbert space
at `x`, evaluated at a trial point `y` by using the Newton step `y - x`. -/
@[expose]
def secondOrderTaylorModelAt (f : E → ℝ) (x : E) : E → ℝ :=
  fun y ↦ Newton.quadraticModel f x (y - x)

/-- At `y`, the second-order Taylor model adds the value at `x`, the gradient pairing
with `y - x`, and half the Hessian quadratic form on `y - x`. -/
@[simp] theorem secondOrderTaylorModelAt_apply (f : E → ℝ) (x y : E) :
    secondOrderTaylorModelAt f x y =
      f x + inner ℝ (∇ f x) (y - x) +
        (1 / 2 : ℝ) * inner ℝ (hessian f x (y - x)) (y - x) :=
  rfl
