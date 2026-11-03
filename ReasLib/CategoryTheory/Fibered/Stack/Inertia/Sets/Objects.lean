/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Setoids.Objects
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inertia objects of stacks in sets

Bundled relative and absolute inertia in `StackOver.Sets`, with direct discrete-fibration
membership and computation on the underlying set-fibred categories.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory.StackOver.Sets

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end CategoryTheory.StackOver.Sets
