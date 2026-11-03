/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Fiber

/-!
# Computation and fullness API for intrinsic displayed fibers

`DisplayedCategory.Fiber` owns the intrinsic category and its inclusion.  This leaf adds the
inverse-to-inclusion operations that downstream code normally expects from a fiber category,
without making the comparison with Mathlib's subtype fiber part of the basic definition.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

namespace DisplayedCategory.Fiber

variable {D : DisplayedCategory C} {X : C}

end DisplayedCategory.Fiber

end CategoryTheory
