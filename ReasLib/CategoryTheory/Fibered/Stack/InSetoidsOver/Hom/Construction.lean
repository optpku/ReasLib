/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms of stacks in setoids

This file provides the direct forgetful and lifting constructions between morphisms of stacks in
setoids and morphisms of the corresponding setoid-fibred categories.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Setoids.Hom

variable {J : GrothendieckTopology C}

namespace toSetoidsMor

end toSetoidsMor

end StackOver.Setoids.Hom

end CategoryTheory
