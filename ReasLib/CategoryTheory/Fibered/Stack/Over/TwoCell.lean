/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Over.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-morphisms of bundled stacks

This file owns the ambient and based-natural-transformation views of `2`-morphisms between
morphisms of bundled stacks.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

namespace StackOver.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end StackOver.Hom

namespace StackOver.Hom₂

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace ofBasedNatTrans

end ofBasedNatTrans

end StackOver.Hom₂

end CategoryTheory
