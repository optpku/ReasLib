/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Forget.Construction

/-!
# Computations for cartesian forgetting from absolute inertia

This leaf exposes the based functor, total functor, object, and arrow underlying
the heterogeneous cartesian forgetful map.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory.BasedCategory.Inertia

variable {C : Type u} [Category.{v} C]

end CategoryTheory.BasedCategory.Inertia
