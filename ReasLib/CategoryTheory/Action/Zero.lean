/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Zero objects in categories of actions

The forgetful functor from bundled actions detects zero objects.  This small bridge is useful
whenever an adjunction transfers injective or projective constructions to an action category.
-/

@[expose] public section

universe w v u

open CategoryTheory.Limits

namespace CategoryTheory.Action

variable {V : Type u} [Category.{v} V] [HasZeroMorphisms V]
variable {G : Type w} [Monoid G]

end CategoryTheory.Action
