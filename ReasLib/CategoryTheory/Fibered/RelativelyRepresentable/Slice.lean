/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map

/-!
# Relative representability of canonical slice maps

Canonical slice maps are relatively representable when the base category has
pullbacks, and their slice base changes are representable.
-/

@[expose] public section

universe u v

namespace CategoryTheory.FiberedCategoryOver.Groupoids.relativelyRepresentable

open scoped Bicategory

end CategoryTheory.FiberedCategoryOver.Groupoids.relativelyRepresentable
