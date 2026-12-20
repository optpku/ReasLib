/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.KrullDimension

/-!
# Pure codimension

A subset of a topological space has pure codimension `d` if each of its irreducible
components has closure of coheight `d` in the ambient space. The components are the
maximal irreducible subsets of the given subset. Coheight is computed in the poset
of irreducible closed subsets of the ambient space, ordered by inclusion.
-/

@[expose] public section

universe u

namespace TopologicalSpace

/-- A subset has pure codimension `d` when the ambient closures of its irreducible
components have coheight `d`. -/
def HasPureCodimension {T : Type u} [TopologicalSpace T] (Z : Set T) (d : ℕ) : Prop :=
  ∀ W : Set T,
    (hW : Maximal (fun V : Set T ↦ IsIrreducible V ∧ V ⊆ Z) W) →
      Order.coheight (⟨closure W, IsIrreducible.closure hW.1.1,
        isClosed_closure⟩ : IrreducibleCloseds T) = (d : ℕ∞)

end TopologicalSpace
