/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Action.Finite.Forget
public import ReasLib.CategoryTheory.Functor.AutTopology
public import ReasLib.Topology.Category.ProfiniteGrp.Completion
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.Topology.Category.FinTopCat

/-!
# Kernels of finite continuous actions

A continuous action of a topological group on a finite discrete set gives a permutation
representation. This module defines its kernel, the subgroup of elements acting trivially on every
point, and supplies the instance that this subgroup is normal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped FintypeCatDiscrete

universe u

namespace CategoryTheory.DiscreteContAction

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The kernel of the permutation representation of `G` on a finite discrete continuous `G`-set. -/
def actionKernel (X : DiscreteContAction FintypeCat.{u} G) : Subgroup G :=
  (MulAction.toPermHom G X.obj.obj.V).ker

/-- The kernel of a permutation representation is normal. -/
instance actionKernel_normal (X : DiscreteContAction FintypeCat.{u} G) :
    (actionKernel G X).Normal :=
  inferInstanceAs ((MulAction.toPermHom G X.obj.obj.V).ker.Normal)

end CategoryTheory.DiscreteContAction
