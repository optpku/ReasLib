module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real
public import ReasLib.Optimization.Optimality.DescentDirection

@[expose] public section

open Filter
open scoped Topology

universe u

/- Definition 8.3: a nonzero vector `d` is a descent direction of `f` at `x` when the
directional difference quotient of `f` at `x` along `d` has a negative right-limit. -/
#check (is_descent_direction_at : ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E], (E → EReal) → E → E → Prop)

/- Definition 8.3: a descent direction is equivalently a nonzero direction admitting a
negative right-limit for the directional difference quotient. -/
#check (is_descent_direction_at_iff : ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal} {x d : E}, is_descent_direction_at f x d ↔ d ≠ 0 ∧ ∃ ℓ : EReal, Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) ∧ ℓ < 0)
