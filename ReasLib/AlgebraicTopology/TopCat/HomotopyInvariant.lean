/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Homotopy.TopCat.Basic

/-!
# Homotopy-invariant functors

`CategoryTheory.Functor.IsHomotopyInvariant` expresses that a functor from topological
spaces to a category sends homotopic continuous maps to equal morphisms.
`CategoryTheory.Functor.IsHomotopyInvariant.map_eq` gives this equality from a specified homotopy.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 1.
-/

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

end CategoryTheory.Functor
