/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Galois.Topology
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.Topology.Category.FinTopCat

@[expose] public section

open CategoryTheory
open scoped FintypeCatDiscrete

universe u

namespace CategoryTheory.DiscreteContAction

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The finite-type-valued forgetful functor on finite discrete continuous `G`-actions. -/
def forgetFintype : DiscreteContAction FintypeCat.{u} G ⥤ FintypeCat.{u} :=
  ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ⋙ Action.forget FintypeCat G

/-- The set-valued view of `forgetFintype`. -/
def forgetType : DiscreteContAction FintypeCat.{u} G ⥤ Type u :=
  forgetFintype G ⋙ FintypeCat.incl

/-- The underlying action on the finite fiber of a discrete continuous action. -/
instance (X : DiscreteContAction FintypeCat.{u} G) :
    MulAction G ((forgetFintype G).obj X) :=
  inferInstanceAs (MulAction G X.obj.obj.V)

end CategoryTheory.DiscreteContAction
