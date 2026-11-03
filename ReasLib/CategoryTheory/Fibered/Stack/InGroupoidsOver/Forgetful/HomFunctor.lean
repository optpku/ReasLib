/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Forgetful.TwoCell
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom-functor action of the groupoid-stack forgetful pseudofunctor

This file records the object and morphism readouts of the functor induced by
`StackOver.Groupoids.forget J` on each Hom category.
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
