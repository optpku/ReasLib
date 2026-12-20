/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.NormNum

/-!
# Upper bounds on affine subspaces

A linear functional bounded above on an affine subspace over an ordered ring
either attains the bound everywhere or is strictly below it everywhere. If the
bound is attained at a point, reflecting any other point through that point
forces its value to equal the bound.
-/

open AffineMap

namespace AffineSubspace

variable {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]

section OrderedRing

variable [PartialOrder 𝕜] [IsOrderedRing 𝕜]

/-- If a linear functional is bounded above by `δ` on an affine subspace and attains
`δ` at one point, it equals `δ` everywhere on that subspace. -/
public theorem eq_of_le_of_eq_at
    (P : AffineSubspace 𝕜 V) (c : V →ₗ[𝕜] 𝕜) (δ : 𝕜)
    {x₀ : V}
    (hx₀ : x₀ ∈ P)
    (htight : c x₀ = δ)
    (hvalid : ∀ x ∈ P, c x ≤ δ) :
    ∀ y ∈ P, c y = δ := by
  intro y hy
  -- Apply validity at `y` and at the reflection of `y` through the tight point `x0`.
  have hy_le : c y ≤ δ := hvalid y hy
  have hreflect_mem : lineMap y x₀ (2 : 𝕜) ∈ P := lineMap_mem (2 : 𝕜) hy hx₀
  have hreflect_le : lineMap (c y) δ (2 : 𝕜) ≤ δ := by
    simpa [htight] using
      (show c.toAffineMap (lineMap y x₀ (2 : 𝕜)) ≤ δ from hvalid _ hreflect_mem)
  -- The reflected inequality becomes `(1 - 2) * c y + 2 * δ ≤ δ`, which forces equality.
  rw [lineMap_apply_ring] at hreflect_le
  norm_num at hreflect_le
  have hδ_le : δ ≤ c y := by
    exact (add_le_add_iff_right δ).mp <|
      by simpa [two_mul, add_comm, add_left_comm, add_assoc] using hreflect_le
  exact le_antisymm hy_le hδ_le

end OrderedRing

section PartialOrder

/-- If a linear functional is bounded above by `δ` on an affine subspace and no point
attains `δ`, the functional is strictly below `δ` everywhere on that subspace. -/
public theorem forall_lt_of_le_of_no_eq
    [PartialOrder 𝕜]
    (P : AffineSubspace 𝕜 V) (c : V →ₗ[𝕜] 𝕜) (δ : 𝕜)
    (hnotight : ¬ ∃ x ∈ P, c x = δ)
    (hvalid : ∀ x ∈ P, c x ≤ δ) :
    ∀ x ∈ P, c x < δ := by
  intro x hx
  -- Excluding tight points turns the valid weak inequality into a strict one.
  have hx_ne : c x ≠ δ := by
    intro hx_eq
    exact hnotight ⟨x, hx, hx_eq⟩
  exact lt_of_le_of_ne (hvalid x hx) hx_ne

end PartialOrder

section OrderedRing

variable [PartialOrder 𝕜] [IsOrderedRing 𝕜]

/-- If a linear functional is bounded above by `δ` on an affine subspace, either it
equals `δ` at every point or it is strictly below `δ` at every point. -/
public theorem forall_eq_or_forall_lt_of_le
    (P : AffineSubspace 𝕜 V) (c : V →ₗ[𝕜] 𝕜) (δ : 𝕜)
    (hvalid : ∀ x ∈ P, c x ≤ δ) :
    (∀ x ∈ P, c x = δ) ∨
      (∀ x ∈ P, c x < δ) := by
  classical
  -- Split on whether the valid inequality is tight at some point of the affine subspace.
  by_cases hEq : ∃ x ∈ P, c x = δ
  · obtain ⟨x0, hx0, hx0_tight⟩ := hEq
    -- A single tight point propagates equality across the whole affine space by reflection.
    exact Or.inl (eq_of_le_of_eq_at P c δ hx0 hx0_tight hvalid)
  · -- Without a tight point, every valid inequality is automatically strict.
    exact Or.inr (forall_lt_of_le_of_no_eq P c δ hEq hvalid)

end OrderedRing

end AffineSubspace
