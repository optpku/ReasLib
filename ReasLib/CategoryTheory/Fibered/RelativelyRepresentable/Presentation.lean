/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.TwoFibreProduct
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.FullyFaithful

/-!
# Slice presentations of relatively representable morphisms
-/

@[expose] public section

universe u v

namespace CategoryTheory.FiberedCategoryOver.Groupoids.relativelyRepresentable

open scoped Bicategory TwoFibreProduct

variable {C : Type u} [Category.{v} C]

end CategoryTheory.FiberedCategoryOver.Groupoids.relativelyRepresentable
