/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Relative.Computations.Action

/-!
# Packaged two-cell computations for fibred relative inertia

This leaf exposes the total-category components of the packaged relative-inertia
pseudofunctor.  It lets downstream users work directly with `pseudofunctor.map₂`
and the local hom functor without unfolding either property lift.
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
