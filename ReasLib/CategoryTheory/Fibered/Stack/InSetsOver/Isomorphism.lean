/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Hom.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphisms of stacks in sets

This file lifts isomorphisms of set-fibred categories to the bundled stack layer and records the
forward and inverse computation rules.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Sets

variable {J : GrothendieckTopology C}

namespace isoOfSets

end isoOfSets

namespace isoOfSets

end isoOfSets

end StackOver.Sets

end CategoryTheory
