/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Subsingleton
public import ReasLib.Set.Graph

/-!
# Set-valued operators

This module defines the inverse and zero set of a set-valued operator and
describes membership in their values and in the graph of a pointwise sum.
-/

@[expose] public section

open scoped Pointwise

universe u v

namespace SetValuedOperator

variable {X : Type u} {Y : Type v}

/-- Membership in the graph of a pointwise sum is witnessed by one value from
each summand whose sum is the given value. -/
@[simp]
theorem mem_graph_add [Add Y] (A B : SetValuedOperator X Y) (x : X) (y : Y) :
    (x, y) ∈ (A + B).graph ↔
      ∃ y₁ ∈ A x, ∃ y₂ ∈ B x, y₁ + y₂ = y := by
  -- Pointwise function and set addition unfold to the two required witnesses.
  rfl

/-- The inverse of a set-valued operator `A` reverses its graph, sending `u : Y`
to the set of `x : X` such that `u ∈ A x`. -/
def inverse (A : SetValuedOperator X Y) : SetValuedOperator Y X := fun u ↦ { x | u ∈ A x }

scoped postfix:max "⁻¹" => SetValuedOperator.inverse

open scoped SetValuedOperator

/-- Membership in the inverse operator is equivalent to reversing the membership relation in
the original operator. -/
@[simp] theorem mem_inverse_iff (A : SetValuedOperator X Y) (u : Y) (x : X) :
    x ∈ A⁻¹ u ↔ u ∈ A x := by
  rfl

/-- The domain of the inverse of a set-valued operator equals the range of the original
operator. -/
@[simp] theorem dom_inverse (A : SetValuedOperator X Y) :
    A.inverse.dom = A.range := by
  ext u
  rw [mem_dom, mem_range_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (mem_inverse_iff A u x).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (mem_inverse_iff A u x).mpr hx⟩

/-- The range of the inverse of a set-valued operator equals the domain of the original
operator. -/
@[simp] theorem range_inverse (A : SetValuedOperator X Y) :
    A.inverse.range = A.dom := by
  ext x
  rw [mem_range_iff, mem_dom]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, (mem_inverse_iff A u x).mp hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, (mem_inverse_iff A u x).mpr hu⟩

/-- The zero set of a set-valued operator consists of the points mapped to a set containing
`0`. -/
def zeros [Zero Y] (A : SetValuedOperator X Y) : Set X := A⁻¹ 0

/-- Membership in the zero set means that `0` belongs to the corresponding value set. -/
@[simp] theorem mem_zeros_iff [Zero Y] (A : SetValuedOperator X Y) (x : X) :
    x ∈ A.zeros ↔ (0 : Y) ∈ A x := by
  rfl

/-- A set-valued operator is at most single-valued when each value set has at most
one element, equivalently when every value over its domain is a singleton. -/
def IsAtMostSingleValued (A : SetValuedOperator X Y) : Prop :=
  ∀ x, (A x).Subsingleton

/-- A set-valued operator is at most single-valued exactly when every value over its
domain is a singleton. -/
theorem isAtMostSingleValued_iff_forall_eq_singleton (A : SetValuedOperator X Y) :
    IsAtMostSingleValued A ↔ ∀ x ∈ A.dom, ∃ y, A x = ({y} : Set Y) := by
  constructor
  · intro hA x hx
    rcases (mem_dom A x).mp hx with ⟨y, hy⟩
    exact ⟨y, (hA x).eq_singleton_of_mem hy⟩
  · intro hA x
    by_cases hx : x ∈ A.dom
    · rcases hA x hx with ⟨y, hy⟩
      rw [hy]
      exact Set.subsingleton_singleton
    · rw [mem_dom] at hx
      rw [Set.not_nonempty_iff_eq_empty] at hx
      rw [hx]
      exact Set.subsingleton_empty

/-- The set-valued operator associated with a function `T : D → Y` sends points of `D` to the
corresponding singleton values and points outside `D` to the empty set. -/
def ofFunction (D : Set X) (T : D → Y) : SetValuedOperator X Y :=
  fun x ↦ { y | ∃ hx : x ∈ D, y = T ⟨x, hx⟩ }

/-- On points of the domain, the operator associated with a function takes the corresponding
singleton value. -/
theorem ofFunction_apply_of_mem (D : Set X) (T : D → Y) {x : X} (hx : x ∈ D) :
    ofFunction D T x = ({T ⟨x, hx⟩} : Set Y) := by
  ext y
  constructor
  · rintro ⟨hx', rfl⟩
    exact Set.mem_singleton _
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hx, rfl⟩

/-- Outside the domain, the operator associated with a function takes the empty value set. -/
theorem ofFunction_apply_of_not_mem (D : Set X) (T : D → Y) {x : X} (hx : x ∉ D) :
    ofFunction D T x = (∅ : Set Y) := by
  ext y
  constructor
  · rintro ⟨hx', _⟩
    exact (hx hx').elim
  · intro hy
    exact False.elim <| Set.notMem_empty y hy

/-- The operator associated with a function on a subset is at most single-valued. -/
theorem isAtMostSingleValued_ofFunction (D : Set X) (T : D → Y) :
    IsAtMostSingleValued (ofFunction D T) := by
  intro x
  by_cases hx : x ∈ D
  · rw [ofFunction_apply_of_mem D T hx]
    exact Set.subsingleton_singleton
  · rw [ofFunction_apply_of_not_mem D T hx]
    exact Set.subsingleton_empty


/-- The graph of the inverse operator is the image of the original graph under coordinate swap. -/
theorem graph_inverse (A : SetValuedOperator X Y) :
    A.inverse.graph = Prod.swap '' A.graph := by
  rw [Set.image_swap_eq_preimage_swap]
  ext p
  cases p
  rfl

/-- Taking the inverse of a composition reverses the order of the inverse operators. -/
theorem inverse_comp {Z : Type*} (B : SetValuedOperator Y Z) (A : SetValuedOperator X Y) :
    (B.comp A).inverse = A.inverse.comp B.inverse := by
  funext z
  ext x
  simp only [mem_inverse_iff, mem_comp]
  exact exists_congr fun y => and_comm

end SetValuedOperator

namespace Function

variable {X : Type u} {Y : Type v}

/-- The inverse of a function `A : X → Set Y` sends `u : Y` to the set of `x : X`
such that `u ∈ A x`. -/
abbrev inverse (A : X → Set Y) : SetValuedOperator Y X := SetValuedOperator.inverse A

/-- The zero set of a function `A : X → Set Y` consists of the `x : X` such that
`0 ∈ A x`. -/
abbrev zeros [Zero Y] (A : X → Set Y) : Set X := SetValuedOperator.zeros A

/-- The singleton-valued set-valued operator associated with a single-valued map on the whole
space. This is the `Set.univ` specialization of `SetValuedOperator.ofFunction`. -/
abbrev toSetValuedOperator (T : X → Y) : SetValuedOperator X Y :=
  SetValuedOperator.ofFunction Set.univ (fun x : Set.univ ↦ T x)

/-- Evaluating `Function.toSetValuedOperator` recovers the corresponding singleton value set. -/
@[simp] theorem toSetValuedOperator_apply (T : X → Y) (x : X) :
    T.toSetValuedOperator x = ({T x} : Set Y) :=
  SetValuedOperator.ofFunction_apply_of_mem Set.univ (fun x : Set.univ ↦ T x) (Set.mem_univ x)

end Function
