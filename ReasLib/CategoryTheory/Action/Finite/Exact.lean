/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Action.Finite.Forget
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Exactness and finite continuous actions

This module re-exports the underlying-set functor for continuous actions of a
topological group on finite discrete sets. It also exposes bundled left exact and
right exact functors, defined by preservation of finite limits and finite colimits
respectively, and bundled exact functors, which preserve both.
-/

@[expose] public section

open CategoryTheory
open scoped FintypeCatDiscrete

universe u

namespace CategoryTheory.DiscreteContAction

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end CategoryTheory.DiscreteContAction
