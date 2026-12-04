/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange

/-!
# Base change for relatively representable morphisms

This module re-exports the base-change theory for morphisms of categories fibred in groupoids.
A morphism is relatively representable if its pullback along every map from a representable
slice fibration is representable over that slice.
-/

@[expose] public section

universe u v

namespace CategoryTheory.FiberedCategoryOver.Groupoids

open scoped Bicategory

end CategoryTheory.FiberedCategoryOver.Groupoids
