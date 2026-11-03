/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Action.SmallBoundClosed

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

variable {G : Type u} [Group G]

#check (Action.IsSmallBoundClosed : ObjectProperty (Action (Type u) G) → Prop)

