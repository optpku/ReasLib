/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Order.Sublevel
public import Mathlib.Topology.Closure

/-!
# Feasible sets containing an initial sublevel set

A feasible set is sufficiently large at a base point when it contains the
point in its interior and contains every point whose objective value is at
most the base value. The definition applies to preorder-valued objectives
on a topological space. The whole space satisfies both conditions.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Section 4.4.
-/

public section

universe u v

open Set

/-- A feasible set `𝓕` is sufficiently large at `x0` for the preorder-valued objective `f` if
`x0` lies in its interior and `𝓕` contains the entire weak sublevel set at `f x0`. -/
@[expose] def IsSufficientlyLargeFeasibleSetAt
    {E : Type u} [TopologicalSpace E] {α : Type v} [Preorder α]
    (f : E → α) (𝓕 : Set E) (x0 : E) : Prop :=
  x0 ∈ interior 𝓕 ∧ (f ⁻¹' Set.Iic (f x0)) ⊆ 𝓕

namespace IsSufficientlyLargeFeasibleSetAt

variable {E : Type u} [TopologicalSpace E] {α : Type v} [Preorder α]
variable {f : E → α} {𝓕 : Set E} {x0 : E}

/-- The whole space is sufficiently large at every point for any preorder-valued objective. -/
@[simp] theorem univ (f : E → α) (x0 : E) :
    IsSufficientlyLargeFeasibleSetAt f Set.univ x0 := by
  simp [IsSufficientlyLargeFeasibleSetAt]

/-- A sufficiently large feasible set contains the base point `x0` in its interior. -/
theorem mem_interior
    (hlarge : IsSufficientlyLargeFeasibleSetAt f 𝓕 x0) :
    x0 ∈ interior 𝓕 :=
  hlarge.1

/-- A sufficiently large feasible set contains every point with objective value at most `f x0`. -/
theorem levelSet_subset
    (hlarge : IsSufficientlyLargeFeasibleSetAt f 𝓕 x0) :
    (f ⁻¹' Set.Iic (f x0)) ⊆ 𝓕 :=
  hlarge.2

/-- A sufficiently large feasible set contains the base point `x0`. -/
@[simp] theorem mem
    (hlarge : IsSufficientlyLargeFeasibleSetAt f 𝓕 x0) :
    x0 ∈ 𝓕 :=
  hlarge.levelSet_subset (mem_levelSet_iff.mpr (le_refl (f x0)))

end IsSufficientlyLargeFeasibleSetAt
