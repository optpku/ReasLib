/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pullback.Map.Construction
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalTransformation

/-!
# Pullback on `2`-cells of fibred categories

This leaf owns the component, total, based, and bundled forms of the `2`-cell action along a
fixed base functor.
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
