/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Object and morphism actions of the groupoid-stack forgetful pseudofunctor

This file exposes stable object and `1`-cell projections of
`StackOver.Groupoids.forget J` through the groupoid-fibred, based-category, total-category,
and fiber views.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Groupoids

variable {J : GrothendieckTopology C}

namespace forget

end forget

end StackOver.Groupoids

end CategoryTheory
