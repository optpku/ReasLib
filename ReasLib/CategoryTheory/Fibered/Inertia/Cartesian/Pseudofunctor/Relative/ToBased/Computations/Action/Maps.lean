/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Relative.ToBased.Construction
public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo.MapArrow.Computations

/-!
# Square-map computations for the fibred-to-based pseudo-comma facade

This leaf includes the selected square comparison isomorphism and both of its directional
component formulas.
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
