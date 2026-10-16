module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real

/-!
# Descent directions for extended-real-valued functions

A descent direction is a nonzero direction along which the right difference quotient of an
extended-real-valued function has a strictly negative limit in `EReal` as the step size tends
to zero from the right.
-/

open Filter
open scoped Topology

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- A nonzero direction `d` is a descent direction of `f` at `x` when the right difference
quotient `(f (x + α • d) - f x) / α` has a negative limit in `EReal` as `α → 0⁺`. -/
public def is_descent_direction_at (f : E → EReal) (x d : E) : Prop :=
  d ≠ 0 ∧
    ∃ ℓ : EReal,
      Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) ∧
        ℓ < 0

/-- A descent direction is equivalently a nonzero direction admitting a negative right-limit
of the right directional difference quotient of `f` at `x`, formed with step sizes `α > 0`. -/
public theorem is_descent_direction_at_iff
    {f : E → EReal} {x d : E} :
    is_descent_direction_at f x d ↔
      d ≠ 0 ∧
        ∃ ℓ : EReal,
          Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) ∧
            ℓ < 0 := by
  rfl

end
