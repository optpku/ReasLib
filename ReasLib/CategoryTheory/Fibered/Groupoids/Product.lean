/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.BaseProjection.Naturality
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift

/-!
# Binary products of categories fibred in groupoids

The product over a common base is the two-fibre product of the canonical base projections.
The universal lift of the cone induced by two morphisms gives their product morphism.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory
open Bicategory
open scoped Bicategory

universe u v

namespace CategoryTheory.FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]

variable {X₁ X₂ Y₁ Y₂ : FiberedCategoryOver.Groupoids.{u, v, max u v, v} C}

end CategoryTheory.FiberedCategoryOver.Groupoids
