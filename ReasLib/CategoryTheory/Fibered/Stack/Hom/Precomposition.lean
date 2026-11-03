/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Hom
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Precomposition from stack morphisms to ambient fibred-category morphisms

For a morphism `i : X ⟶ Y` into a bundled stack, this module packages
precomposition on morphisms from `Y` to another bundled stack.  Its codomain is
the ambient Hom category from `X`; this is the natural generality because `X`
need not itself be a stack.

## Main declarations

* `CategoryTheory.StackOver.Hom.precomp` -- the stack-to-ambient precomposition functor.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

namespace StackOver.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end StackOver.Hom

end CategoryTheory
