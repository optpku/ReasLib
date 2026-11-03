/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiber actions of morphisms of fibred categories

This leaf exposes the action of morphisms and `2`-morphisms in
`FiberedCategoryOver C` on total categories and standard fibers.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w vS

namespace CategoryTheory

open BasedFunctor
open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver

variable {X Y : FiberedCategoryOver C}

end FiberedCategoryOver

end CategoryTheory
