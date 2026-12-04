/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso
public import ReasLib.CategoryTheory.Fibered.Representable.Presentation

/-!
# Comparing presentations by slice fibrations

This module re-exports the correspondence between morphisms of categories fibred in groupoids
with chosen slice presentations, modulo `2`-isomorphism, and maps between their representing
objects. It also re-exports based natural isomorphisms constructed from vertical components
and the natural isomorphisms of total-category functors induced by invertible `2`-cells.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.FiberedCategoryOver.Groupoids
open scoped Bicategory
universe u v
namespace CategoryTheory.FiberedCategoryOver.Groupoids.Presentation
variable {C : Type u} [Category.{v} C]
variable {𝒳 𝒴 : FiberedCategoryOver.Groupoids C} {X Y : C}

end CategoryTheory.FiberedCategoryOver.Groupoids.Presentation
