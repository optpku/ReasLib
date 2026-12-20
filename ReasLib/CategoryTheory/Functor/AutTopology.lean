/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Pointwise convergence of automorphisms

For a type `X`, `Aut.typeTopologicalSpace` equips `Aut X` with the topology
of pointwise convergence on discrete `X`. It is the coarsest topology making
evaluation at each point continuous. A basic neighborhood of an automorphism
consists of the automorphisms agreeing with it on a specified finite set of
points.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

namespace Aut

/-- Automorphisms of a type carry the topology of pointwise convergence on
the discrete underlying type. -/
instance typeTopologicalSpace (X : Type w) : TopologicalSpace (Aut X) :=
  ⨅ x : X, TopologicalSpace.induced (fun automorphism : Aut X ↦ automorphism.asIso.hom x) ⊥

end Aut

namespace Functor

variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w)

end Functor

end CategoryTheory
