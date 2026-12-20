/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.IsConnected
import Mathlib.Tactic.CrossRefAttribute

/-!
# Zigzags in groupoids

In a groupoid, zigzag-connectedness and isomorphism are the same relation. This neutral fact is
independent of any quotient construction built from connected components.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Zigzag

variable {J : Type u} [Category.{v} J] [IsGroupoid J]

end CategoryTheory.Zigzag

namespace CategoryTheory

/-- A nonempty groupoid is connected exactly when any two objects are isomorphic. -/
theorem groupoid_isConnected_iff_isomorphic (G : Type u) [Groupoid.{v} G] [Nonempty G] :
    IsConnected G ↔ ∀ x y : G, Nonempty (x ≅ y) := by
  constructor
  · intro h x y
    let _ : IsConnected G := h
    simpa using
      Nonempty.map ((Groupoid.isoEquivHom x y).symm) (nonempty_hom_of_preconnected_groupoid x y)
  · intro h
    exact zigzag_isConnected fun x y ↦ by
      rcases h x y with ⟨e⟩
      exact Zigzag.of_hom e.hom

end CategoryTheory
