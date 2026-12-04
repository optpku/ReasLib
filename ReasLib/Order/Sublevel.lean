module

public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.CompleteLattice.Basic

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

/-- The weak sublevel set at a threshold strictly above the infimum is nonempty. -/
theorem Set.nonempty_weakSublevel_of_iInf_lt {X α : Type*} [CompleteLinearOrder α]
    {f : X → α} {a : α} (h : (⨅ x, f x) < a) : (f ⁻¹' Set.Iic a).Nonempty := by
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp h
  exact ⟨x, mem_levelSet_iff.mpr hx.le⟩
