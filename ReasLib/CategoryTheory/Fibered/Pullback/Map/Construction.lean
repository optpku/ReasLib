/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pullback.Basic
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Cartesian
public import ReasLib.CategoryTheory.Fibered.CategoryOver.CartesianHom
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback on morphisms of fibred categories

This leaf owns the total, based, and bundled `1`-cell action of pullback along a fixed base
functor.
-/

@[expose] public section

noncomputable section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Limits
open scoped Bicategory

namespace FiberedCategoryOver.Pullback

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable (u : C ⥤ D)

end FiberedCategoryOver.Pullback

end CategoryTheory
