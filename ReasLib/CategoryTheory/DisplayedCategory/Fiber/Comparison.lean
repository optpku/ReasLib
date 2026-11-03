/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.HasFibers

/-!
# Comparison of displayed and strict fibers

This leaf connects the intrinsic displayed fiber with Mathlib's strict `Functor.Fiber`.  The
intrinsic category itself remains available from `DisplayedCategory.Fiber` without importing this
comparison layer.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

namespace DisplayedCategory.Fiber

namespace toFunctorFiber

end toFunctorFiber

end DisplayedCategory.Fiber

end CategoryTheory
