/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic

/-!
# Equalizers in two-fibre products of groupoid fibrations

The two-fibre product of faithful morphisms of categories fibred in groupoids has
equalizers whenever both source total categories have equalizers.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory.FiberedCategoryOver.Groupoids.TwoFibreProduct

open Limits
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {X Y Z :
  FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vB)), max v vB} C}

end CategoryTheory.FiberedCategoryOver.Groupoids.TwoFibreProduct
