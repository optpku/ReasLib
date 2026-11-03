/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Objects.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibred inertia object computations

This module exposes the canonical total-category, projection, and based-owner
readouts for bundled inertia objects.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

/- Proof strategy: unfold `relativeInertia` and `FiberedCategoryOver.ofFunctor`. -/

/- Proof strategy: unfold `relativeInertia` and use `FiberedCategoryOver.ofFunctor.p`. -/

/- Proof strategy: rewrite `relativeInertia.p` and apply
`CategoryTheory.RelativeInertia.projection.obj`. -/

/- Proof strategy: rewrite `relativeInertia.p` and apply
`CategoryTheory.RelativeInertia.projection.map`. -/

/- Proof strategy: apply `BasedCategory.ext`; the total category, category structure, and
projection are the same neutral relative-inertia data. -/

/- Proof strategy: apply `BasedCategory.ext`; both objects use the same total category, category
structure, and projection. -/

/- Proof strategy: combine `inertia.toBasedCategory` with `BasedCategory.inertia.obj`. -/

/- Proof strategy: combine `inertia.toBasedCategory` with `BasedCategory.inertia.p`. -/

/- Proof strategy: rewrite `inertia.p` and apply
`CategoryTheory.RelativeInertia.projection.obj`. -/

/- Proof strategy: rewrite `inertia.p` and apply
`CategoryTheory.RelativeInertia.projection.map`. -/

end FiberedCategoryOver
end CategoryTheory
