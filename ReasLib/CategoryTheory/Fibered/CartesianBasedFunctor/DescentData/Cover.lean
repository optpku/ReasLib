/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.DescentData.Chosen
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.DescentData.FiberedCategoryOver.Action
public import ReasLib.CategoryTheory.Sites.Cover.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent-data action over a bundled cover

A cartesian based functor acts on descent data for the arrow family of every bundled cover.  This
is a cover-indexed specialization of the general selected-cleavage action; it does not require a
stack condition on either projection.

## Main declarations

* `CategoryTheory.CartesianBasedFunctor.Descent.Cover.functor` is the universe-polymorphic owner.
* `CategoryTheory.FiberedCategoryOver.Descent.Cover.functor` is the fixed-owner specialization.
-/

@[expose] public section

universe v₁ u₁ uS₁ vS₁ uS₂ vS₂

namespace CategoryTheory

open Functor Limits

variable {C : Type u₁} [Category.{v₁} C]

namespace CartesianBasedFunctor.Descent

end CartesianBasedFunctor.Descent

namespace FiberedCategoryOver.Descent

variable {A B : FiberedCategoryOver C}

end FiberedCategoryOver.Descent

end CategoryTheory
