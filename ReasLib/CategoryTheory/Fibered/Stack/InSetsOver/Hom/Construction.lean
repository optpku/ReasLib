/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Hom.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Basic

/-!
# Morphisms of stacks in sets

This file provides the direct forgetful and lifting constructions between morphisms of stacks in
sets and morphisms of the corresponding set-fibred categories.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Sets.Hom

variable {J : GrothendieckTopology C}

end StackOver.Sets.Hom

end CategoryTheory
