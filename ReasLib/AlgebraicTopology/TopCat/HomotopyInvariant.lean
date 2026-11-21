module

public import Mathlib.Topology.Homotopy.TopCat.Basic

@[expose] public section

universe u v

open CategoryTheory

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

/-- A functor from topological spaces to a category is homotopy invariant when it
sends homotopic maps to the same morphism. -/
class IsHomotopyInvariant (A : TopCat ⥤ C) : Prop where
  /-- Homotopic maps have equal images under a homotopy-invariant functor. -/
  map_eq {X Y : TopCat} {p q : X ⟶ Y} (H : TopCat.Homotopy p q) : A.map p = A.map q

/-- A homotopy-invariant functor sends homotopic maps to equal morphisms. -/
theorem map_eq_of_homotopy
    {A : TopCat ⥤ C} [A.IsHomotopyInvariant] {X Y : TopCat}
    {p q : X ⟶ Y} (H : TopCat.Homotopy p q) :
    A.map p = A.map q :=
  IsHomotopyInvariant.map_eq H

end CategoryTheory.Functor
