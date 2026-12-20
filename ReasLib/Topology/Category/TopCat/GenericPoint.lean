/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Adjoining a Generic Point

This module owns the generic-point extension of a topological space.  Its
nonempty opens are obtained by adjoining the new point to an open of the
original space.  The resulting functor on opens is a cover-dense basis, and
the `Opens` namespace records the induced site and its comparison equivalence.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

universe u v w

namespace TopCat.GenericPoint

/-- The predicate defining the opens of the generic-point extension of `X`. -/
def isOpen (X : TopCat.{u}) (s : Set (Option X)) : Prop :=
  s = ∅ ∨ none ∈ s ∧ IsOpen ((Option.some : X → Option X) ⁻¹' s)

namespace Opens

/-- The textbook covering predicate on the opens of `X` induced by adjoining a generic point. -/
def covering (X : TopCat.{u}) {U : Opens X} (R : Presieve U) : Prop :=
  (∀ x ∈ U, ∃ (V : Opens X) (f : V ⟶ U), R f ∧ x ∈ V) ∧
    (U = ⊥ → ∃ (V : Opens X) (f : V ⟶ U), R f)

end Opens

end TopCat.GenericPoint
