/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Linearized quadratic proximal models

At a base point `b`, the model adds a linear term with slope `p` and
a squared-norm term with coefficient `a / 2` to the cost `f`. Both terms
are evaluated on the displacement `u - b`. The correction is finite,
so a value of `+∞` in the original cost remains `+∞` in the model.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linearized quadratic model adds to the cost `f` the linear term with slope `p`
and the squared norm penalty with coefficient `a / 2`, both centered at `b`. -/
@[expose] noncomputable def proximal_linearized_model
    (f : E → WithTop ℝ) (b p : E) (a : ℝ) (u : E) : WithTop ℝ :=
  f u + WithTop.some (inner ℝ (u - b) p + (a / 2) * ‖u - b‖ ^ 2)

/-- At `u`, the model is the cost `f u` plus the finite lift of the linear and
quadratic terms in the displacement `u - b`. -/
theorem proximal_linearized_model_apply
    (f : E → WithTop ℝ) (b p : E) (a : ℝ) (u : E) :
    proximal_linearized_model f b p a u =
      f u + WithTop.some (inner ℝ (u - b) p + (a / 2) * ‖u - b‖ ^ 2) :=
  rfl
