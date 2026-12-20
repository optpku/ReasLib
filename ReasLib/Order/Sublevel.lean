/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.CompleteLattice.Basic

/-!
# Weak sublevel sets

The weak sublevel set at a threshold `a` is the preimage of the closed lower ray
`Set.Iic a`. Its members are precisely the points `x` with `f x ≤ a`.
For a function into a complete linear order, a threshold strictly above the
infimum of the function values gives a nonempty weak sublevel set.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 1.
-/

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
