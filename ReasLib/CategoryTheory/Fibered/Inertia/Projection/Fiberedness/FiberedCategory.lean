/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fiberedness.Relative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibred-category-over inertia projection fibredness

This leaf exposes the morphism-level specialization for `FiberedCategoryOver`.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

namespace FiberedCategoryOver

open scoped Bicategory

namespace RelativeInertia

namespace Projection

namespace Fibered

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

/- Proof strategy: apply `CategoryTheory.RelativeInertia.Projection.Fibered.ofCartesian` to
`toCartesianBasedFunctor F`. -/

end Fibered

end Projection

end RelativeInertia

end FiberedCategoryOver

end CategoryTheory
