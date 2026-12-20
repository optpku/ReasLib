/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.Topology.Category.FinTopCat

/-!
# The underlying-set functor for finite continuous actions

For a topological group `G`, `DiscreteContAction.forgetFinite` sends a finite
discrete continuous `G`-action to its underlying type and an equivariant
morphism to its underlying function.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory
open scoped FintypeCatDiscrete

universe u

namespace CategoryTheory.DiscreteContAction

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The underlying-set functor on finite discrete continuous actions of a topological group. -/
def forgetFinite : DiscreteContAction FintypeCat.{u} G ⥤ Type u :=
  CategoryTheory.forget (DiscreteContAction FintypeCat.{u} G)

end CategoryTheory.DiscreteContAction
