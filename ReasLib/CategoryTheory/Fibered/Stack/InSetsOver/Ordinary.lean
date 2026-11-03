/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Isomorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinary-category interface for stacks in sets

This file packages the object and morphism projections as an ordinary functor and gives its
isomorphism-level API.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Sets

variable {J : GrothendieckTopology C}

end StackOver.Sets

end CategoryTheory
