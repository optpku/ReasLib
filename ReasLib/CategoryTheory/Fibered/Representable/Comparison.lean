/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso
public import ReasLib.CategoryTheory.Fibered.Representable.Presentation

@[expose] public section
open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.FiberedCategoryOver.Groupoids
open scoped Bicategory
universe u v
namespace CategoryTheory.FiberedCategoryOver.Groupoids.Presentation
variable {C : Type u} [Category.{v} C]
variable {𝒳 𝒴 : FiberedCategoryOver.Groupoids C} {X Y : C}

end CategoryTheory.FiberedCategoryOver.Groupoids.Presentation
