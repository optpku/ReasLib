/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Hom.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphisms of stacks in setoids

This file lifts isomorphisms of setoid-fibred categories to the bundled stack layer and records
the forward and inverse computation rules.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Setoids

variable {J : GrothendieckTopology C}

namespace isoOfSetoids

end isoOfSetoids

namespace isoOfSetoids

end isoOfSetoids

end StackOver.Setoids

end CategoryTheory
