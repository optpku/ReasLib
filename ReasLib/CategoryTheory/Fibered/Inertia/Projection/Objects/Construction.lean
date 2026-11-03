/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fiberedness.FiberedCategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibred inertia object constructions

This module owns the bundled relative and absolute inertia objects.  Their
projection and total-category readout lemmas are provided by `Computations`.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

namespace Implementation

/- Proof strategy: unfold `BasedCategory.isFibered`, rewrite the projection with
`BasedCategory.relativeInertia.p`, and apply
`RelativeInertia.Projection.Fibered.ofCartesian`. -/

/- Proof strategy: unfold `BasedCategory.isFibered` and use
`BasedCategory.Inertia.Projection.Fibered.self`. -/

end Implementation

end FiberedCategoryOver
end CategoryTheory
