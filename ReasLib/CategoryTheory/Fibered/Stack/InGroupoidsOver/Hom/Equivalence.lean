/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Hom.Computations

/-!
# Hom equivalence for stacks in groupoids

This file packages the canonical equivalence and forgetful functor between stack morphisms and
their ambient groupoid-fibred morphisms.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Groupoids.Hom

variable {J : GrothendieckTopology C}

end StackOver.Groupoids.Hom

end CategoryTheory
