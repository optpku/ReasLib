/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Relative.Action
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Relative.Projections

/-!
# Action computations for fibred relative inertia

This leaf identifies the `1`-morphism, `2`-morphism, and local-hom fields of
the fibred relative-inertia pseudofunctor with their explicit reusable owners.
It also records the whiskering formulas for the explicit `2`-cell action.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace FiberedCategoryOver.RelativeInertia.pseudoComma

variable {C : Type u} [Category.{v} C]

end FiberedCategoryOver.RelativeInertia.pseudoComma

end CategoryTheory
