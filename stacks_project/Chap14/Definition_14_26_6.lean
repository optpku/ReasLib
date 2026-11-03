/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyCategory.Equiv
import StacksCheckRecall

@[expose] public section

/-!
@stack 019N

# Source-facing bridge for Definition 14.26.6

Definition 14.26.6 defines simplicial homotopy equivalences between simplicial objects.
The canonical owner declarations now live in the shared library module
`AlgebraicTopology.SimplicialObject.HomotopyEquiv`.
-/

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]
variable (U V : SimplicialObject C) (a : U ⟶ V)

/- Definition 14.26.6 (1): a morphism is a homotopy equivalence when it admits a two-sided
inverse up to simplicial homotopy. -/
@[stacks 019N "Definition 14.26.6 (1): homotopy-equivalence morphism"]
#check (SimplicialObject.IsHomotopyEquivalence a : Prop)

/- Definition 14.26.6 (2): two simplicial objects are homotopy equivalent when such data exist. -/

/- The morphism predicate is exposed as a reusable morphism property. -/
#check (SimplicialObject.homotopyEquivalences C :
  MorphismProperty (SimplicialObject C))

/- The structured source presentation is the reusable relation-level data. -/
#check (HomRel.Equiv (SimplicialObject.homotopyRel C) U V : Type _)
#check HomRel.Equiv.toIso

/- Canonically, these are exactly the maps that become isomorphisms after quotienting by
simplicial homotopy. -/

