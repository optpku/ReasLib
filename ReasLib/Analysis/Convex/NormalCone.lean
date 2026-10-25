/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar

@[expose] public section

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The normal cone of a set at a point consists of the algebraic linear functionals that
are nonpositive on every feasible displacement, provided the point belongs to the set.
At a point outside the set, the normal cone is empty. -/
def normal_cone (S : Set E) (x : E) : Set (Module.Dual ℝ E) :=
  { y | x ∈ S ∧ y ∈ -PointedCone.dual (Module.Dual.eval ℝ E) (S -ᵥ ({x} : Set E)) }

@[inherit_doc normal_cone] notation:max "N[" S "](" x ")" => normal_cone S x

/-- At a feasible point, the normal cone is the negative dual cone of the set of feasible
displacements. -/
@[simp] lemma normal_cone_eq_polar_cone_of_mem (S : Set E) {x : E} (hx : x ∈ S) :
    normal_cone S x =
      (-PointedCone.dual (Module.Dual.eval ℝ E) (S -ᵥ ({x} : Set E)) :
        Set (Module.Dual ℝ E)) := by
  ext y
  simp [normal_cone, hx]

/-- At a point in the set, membership in the normal cone is equivalent to being nonpositive
on every feasible displacement. -/
lemma mem_normal_cone (S : Set E) {x : E} (hx : x ∈ S) (y : Module.Dual ℝ E) :
    y ∈ normal_cone S x ↔ ∀ z ∈ S, y (z - x) ≤ 0 := by
  rw [normal_cone_eq_polar_cone_of_mem S hx]
  change y ∈ -PointedCone.dual (Module.Dual.eval ℝ E) (S -ᵥ ({x} : Set E)) ↔
    ∀ z ∈ S, y (z - x) ≤ 0
  have hmem :
      y ∈ -PointedCone.dual (Module.Dual.eval ℝ E) (S -ᵥ ({x} : Set E)) ↔
        ∀ z ∈ S -ᵥ ({x} : Set E), y z ≤ 0 := by
    simp [PointedCone.mem_dual]
  rw [hmem, Set.vsub_singleton]
  constructor
  · intro hy z hz
    exact hy (z - x) ⟨z, hz, rfl⟩
  · intro hy
    rintro _ ⟨z, hz, rfl⟩
    exact hy z hz

/-- Outside the set, the normal cone is empty. -/
lemma normal_cone_eq_empty_of_not_mem (S : Set E) {x : E} (hx : x ∉ S) :
    normal_cone S x = ∅ := by
  ext y
  simp [normal_cone, hx]

end
