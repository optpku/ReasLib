/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Monotone.Defs

/-!
# Intersections in antitone families of subgroups

In an antitone family of subgroups indexed by a preorder, the intersection
of the subgroups at two indices lies in the subgroup at every common lower
bound of those indices. The lemmas express this containment using two
inequalities, membership in the set of lower bounds, or a greatest lower
bound.
-/

@[expose] public section

universe u v

namespace Subgroup

variable {G : Type u} [Group G]
variable {α : Type v} [Preorder α]

/-- For an antitone family of subgroups, the infimum at two vertices is contained in
the subgroup at every common predecessor of those vertices. -/
theorem inf_le_of_common_predecessor {Γ : α → Subgroup G} (hΓ : Antitone Γ)
    {C₁ C₂ D : α} (hDC₁ : D ≤ C₁) (hDC₂ : D ≤ C₂) :
    Γ C₁ ⊓ Γ C₂ ≤ Γ D := by
  simpa using inf_le_inf (hΓ hDC₁) (hΓ hDC₂)

/-- Membership in the lower bounds of two vertices implies the corresponding subgroup infimum
is contained in the subgroup attached to that common predecessor. -/
theorem inf_le_of_mem_lowerBounds {Γ : α → Subgroup G} (hΓ : Antitone Γ)
    {C₁ C₂ D : α} (hD : D ∈ lowerBounds ({C₁, C₂} : Set α)) :
    Γ C₁ ⊓ Γ C₂ ≤ Γ D := by
  exact inf_le_of_common_predecessor hΓ (hD <| by simp) (hD <| by simp)

/-- A greatest lower bound of two vertices is a common predecessor, so the subgroup infimum
is contained in the subgroup attached to that greatest lower bound. -/
theorem inf_le_of_isGLB {Γ : α → Subgroup G} (hΓ : Antitone Γ)
    {C₁ C₂ D : α} (hD : IsGLB ({C₁, C₂} : Set α) D) :
    Γ C₁ ⊓ Γ C₂ ≤ Γ D := by
  exact inf_le_of_mem_lowerBounds hΓ hD.1

end Subgroup

