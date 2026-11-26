module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E]

/-- The cubically regularized objective associated to `f`, the reference point
`x₀`, and the parameter `δ` is the function `x ↦ f x + (δ / 3) * ‖x - x₀‖^3`. -/
def cubicallyRegularizedObjective
    (f : E → ℝ) (δ : ℝ) (x0 : E) : E → ℝ :=
  fun x ↦ f x + (δ / 3) * ‖x - x0‖ ^ (3 : ℕ)

/-- Evaluating the cubically regularized objective at `x` adds the defining cubic penalty
centered at `x₀` to `f x`. -/
@[simp]
theorem cubicallyRegularizedObjective_apply
    (f : E → ℝ) (δ : ℝ) (x0 x : E) :
    cubicallyRegularizedObjective f δ x0 x =
      f x + (δ / 3) * ‖x - x0‖ ^ (3 : ℕ) :=
  rfl

/-- A nonnegative cubic regularization parameter can only increase the objective value. -/
theorem le_cubicRegularizedObjective_of_nonneg
    (f : E → ℝ) (x0 x : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    f x ≤ cubicallyRegularizedObjective f δ x0 x := by
  rw [cubicallyRegularizedObjective_apply]
  exact le_add_of_nonneg_right (by positivity)
