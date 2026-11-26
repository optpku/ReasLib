module

public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs

public section

universe u v

variable {E : Type u} {α : Type v} [Preorder α]

/-- A point belongs to the weak sublevel set of `f` at `a` exactly when `f x ≤ a`. -/
@[simp] theorem mem_levelSet_iff {f : E → α} {a : α} {x : E} :
    x ∈ f ⁻¹' Set.Iic a ↔ f x ≤ a :=
  Iff.rfl

/-- The weak sublevel set of `f` at `a` is the set of points where `f x ≤ a`. -/
theorem levelSet_eq_setOf (f : E → α) (a : α) :
    (f ⁻¹' Set.Iic a : Set E) = {x : E | f x ≤ a} :=
  rfl
