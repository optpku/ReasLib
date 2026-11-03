/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Forgetful.Action
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-cell action of the groupoid-stack forgetful pseudofunctor

This file names the groupoid-fibred, based, total-category, and fiber projections of stack
`2`-cells and records their identity, composition, and pseudofunctor readouts.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Groupoids

variable {J : GrothendieckTopology C}

namespace Hom₂

end Hom₂

namespace forget

end forget

end StackOver.Groupoids

end CategoryTheory
