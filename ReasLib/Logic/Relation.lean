/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Logic.Basic
public import Mathlib.Data.Set.Basic

/-!
# Binary relations and equivalence classes

A binary relation on a set can be represented as a set of ordered pairs or as a
predicate on two elements of the subtype. This module gives the equivalence between
these representations and defines the class of elements related to a given point.

For a reflexive, symmetric, and transitive relation, every point belongs to its
own equivalence class. Any class containing the point equals its own class, and
two points are related exactly when their classes coincide.
-/

public section

namespace ReasLib.Relation

universe u
variable {X : Type u}

universe v

variable {α : Type v}

/-- A binary relation on a set is a set of ordered pairs of elements of that set. -/
abbrev BinaryRelationOn (A : Set α) : Type _ :=
  Set (Subtype A × Subtype A)

/-- Pair-subset relations on a set are equivalent to curried relations on its subtype. -/
def binaryRelationOn_equiv_relation (A : Set α) :
    BinaryRelationOn A ≃ (Subtype A → Subtype A → Prop) := by
  classical
  refine
    { toFun := fun R x y => (x, y) ∈ R
      invFun := fun r => {p | r p.1 p.2}
      left_inv := ?_
      right_inv := ?_ }
  · intro R
    ext p
    rfl
  · intro r
    funext x y
    rfl

/-- The equivalence class of an element is the set of elements related to it. -/
def equivalenceClass (A : Set α) (R : Subtype A → Subtype A → Prop) (a : Subtype A) :
    Set (Subtype A) :=
  {x | R a x}

/-- A relation is an equivalence relation exactly when it is reflexive, symmetric,
and transitive. -/
theorem equivalence_iff (R : X → X → Prop) :
    (Std.Refl R ∧ Std.Symm R ∧ IsTrans X R) ↔ Equivalence R := by
  constructor
  · rintro ⟨hR, hS, hT⟩
    refine ⟨?_, ?_, ?_⟩
    · exact hR.refl
    · intro x y hxy
      exact hS.symm x y hxy
    · intro x y z hxy hyz
      exact hT.trans _ _ _ hxy hyz
  · intro h
    constructor
    · exact ⟨h.refl⟩
    · constructor
      · exact ⟨fun _ _ hxy ↦ h.symm hxy⟩
      · exact ⟨fun _ _ _ hxy hyz ↦ h.trans hxy hyz⟩

/-- Every element belongs to its own equivalence class, and every class containing
that element equals its class. -/
theorem equivalenceClass_unique (R : X → X → Prop) (hR : Equivalence R) (a : X) :
    a ∈ Set.ofPred (R a) ∧
      ∀ b : X, a ∈ Set.ofPred (R b) → Set.ofPred (R b) = Set.ofPred (R a) := by
  constructor
  · exact hR.refl a
  · intro b hab
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hba : R a b := hR.symm hab
      exact hR.trans hba hx
    · intro hx
      exact hR.trans hab hx

/-- Two elements are related by an equivalence relation exactly when their
row equivalence classes are equal. -/
theorem related_iff_equivalenceClass_eq (R : X → X → Prop) (hR : Equivalence R)
    (a b : X) : R a b ↔ Set.ofPred (R a) = Set.ofPred (R b) := by
  constructor
  · intro h
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hba : R b a := hR.symm h
      exact hR.trans hba hx
    · intro hx
      exact hR.trans h hx
  · intro h
    have ha : a ∈ Set.ofPred (R a) := hR.refl a
    have : a ∈ Set.ofPred (R b) := by simpa [h] using ha
    exact hR.symm this

end ReasLib.Relation
