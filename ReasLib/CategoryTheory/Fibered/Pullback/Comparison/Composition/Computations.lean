/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pullback.Comparison.Composition.Equivalence
public import ReasLib.CategoryTheory.Fibered.Pullback.Map

/-!
# Computations for pullback composition

Underlying based functors, total functors, object and morphism formulas, projection equations,
and naturality with respect to `Pullback.mapCanonical`.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.FiberedCategoryOver.Pullback.Comp

universe u v w vS

variable {C D E : Type u}
variable [Category.{v} C] [Category.{v} D] [Category.{v} E]
variable (u₀ : C ⥤ D) (v₀ : D ⥤ E)
variable (X : FiberedCategoryOver.{u, v, w, vS} E)

end CategoryTheory.FiberedCategoryOver.Pullback.Comp
