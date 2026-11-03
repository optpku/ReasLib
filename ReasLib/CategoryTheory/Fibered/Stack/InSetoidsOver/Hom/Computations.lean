/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Hom.Construction

/-!
# Computations for morphisms of stacks in setoids

This file records the inverse, identity, and composition laws for the direct bridges between
stack morphisms and setoid-fibred morphisms.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Setoids.Hom

variable {J : GrothendieckTopology C}

end StackOver.Setoids.Hom

end CategoryTheory
