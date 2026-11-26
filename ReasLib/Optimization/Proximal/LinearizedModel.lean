module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.InnerProductSpace.Basic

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
