/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Cone
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Defs
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
public import ReasLib.Analysis.Convex.FunctionOn

/-!
# Barrier cones and support functions

The barrier cone of a set consists of the real linear functionals
that are bounded above on the set. In finite real coordinates,
these functionals are represented by dot products. The coordinate
barrier cone is closed under addition and positive scaling and
coincides with the effective domain of the coordinate support function.
-/

@[expose] public section

/-- The barrier cone of a convex set `C` is the set of all vectors `x*`
such that there exists `β ∈ ℝ` with `⟪x, x*⟫ ≤ β` for every `x ∈ C`. -/
def Set.coordinateBarrierCone (n : Nat) (C : Set (Fin n → Real)) : Set (Fin n → Real) :=
  {xstar : Fin n → Real | ∃ β : Real, ∀ x ∈ C, x ⬝ᵥ xstar ≤ β}

/-- Membership in the coordinate barrier cone means that the dot products on the set have a
common real upper bound. -/
theorem Set.mem_coordinateBarrierCone_iff (n : Nat) (C : Set (Fin n → ℝ))
    (xstar : Fin n → ℝ) :
    xstar ∈ Set.coordinateBarrierCone n C ↔ ∃ β : ℝ, ∀ x ∈ C, x ⬝ᵥ xstar ≤ β :=
  Iff.rfl

/-- The barrier cone is closed under positive scalar multiplication. -/
lemma Set.coordinateBarrierCone_smul_mem (n : Nat) (C : Set (Fin n → Real)) {xstar : Fin n → Real}
    (hx : xstar ∈ Set.coordinateBarrierCone n C) {t : Real} (ht : 0 < t) :
    t • xstar ∈ Set.coordinateBarrierCone n C := by
  rcases hx with ⟨β, hxβ⟩
  refine ⟨t * β, ?_⟩
  intro x hxC
  rw [dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hxβ x hxC) ht.le

/-- The barrier cone is closed under addition. -/
lemma Set.coordinateBarrierCone_add_mem (n : Nat) (C : Set (Fin n → Real)) {xstar1 : Fin n → Real}
    (hx1 : xstar1 ∈ Set.coordinateBarrierCone n C) {xstar2 : Fin n → Real} (hx2 : xstar2 ∈ Set.coordinateBarrierCone n C) :
    xstar1 + xstar2 ∈ Set.coordinateBarrierCone n C := by
  rcases hx1 with ⟨β1, hx1β⟩
  rcases hx2 with ⟨β2, hx2β⟩
  refine ⟨β1 + β2, ?_⟩
  intro x hxC
  have h1 : x ⬝ᵥ xstar1 ≤ β1 := hx1β x hxC
  have h2 : x ⬝ᵥ xstar2 ≤ β2 := hx2β x hxC
  have hsum : x ⬝ᵥ xstar1 + x ⬝ᵥ xstar2 ≤ β1 + β2 := add_le_add h1 h2
  simpa [dotProduct_add] using hsum

/-- For a convex set `C ⊆ ℝ^n`, the barrier cone of `C` is a convex cone. -/
theorem Set.isConvexCone_coordinateBarrierCone (n : Nat) (C : Set (Fin n → Real)) (_hC : Convex Real C) :
    IsConvexCone n (Set.coordinateBarrierCone n C) := by
  refine (isConvexCone_iff_add_closed_and_pos_smul_closed n (Set.coordinateBarrierCone n C)).2 ?_
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    exact Set.coordinateBarrierCone_add_mem n C hx hy
  · intro x hx t ht
    exact Set.coordinateBarrierCone_smul_mem n C hx ht

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The barrier cone of a set `C` is the set of all linear functionals `φ` that are bounded above
on `C`, i.e. there exists `β` with `φ x ≤ β` for every `x ∈ C`. -/
def Set.barrierCone (C : Set E) : Set (Module.Dual ℝ E) :=
  {φ : Module.Dual ℝ E | ∃ β : ℝ, ∀ x ∈ C, φ x ≤ β}

/-- A linear functional belongs to the barrier cone of `C` exactly when its values on
`C` have a common real upper bound. -/
theorem Set.mem_barrierCone_iff (C : Set E) (φ : Module.Dual ℝ E) :
    φ ∈ C.barrierCone ↔ ∃ β : ℝ, ∀ x ∈ C, φ x ≤ β :=
  Iff.rfl

end

/-- The directions with bounded dot products on a set are the effective domain of its
extended-real coordinate support function. -/
theorem Set.coordinateBarrierCone_eq_effectiveDomain_support {n : ℕ}
    (C : Set (Fin n → ℝ)) :
    Set.coordinateBarrierCone n C = effectiveDomain Set.univ (SupportFunction.coordinate C) := by
  rw [effectiveDomain_eq]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_coordinateBarrierCone_iff]
  exact (SupportFunction.coordinate_lt_top_iff C p).symm
