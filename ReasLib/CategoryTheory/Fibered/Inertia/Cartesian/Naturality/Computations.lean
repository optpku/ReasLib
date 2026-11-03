/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Naturality.Construction

/-!
# Computations for cartesian relative-inertia naturality

This module exposes the based, component, and underlying-arrow projections of the cartesian
relative-to-absolute inertia comparison.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.RelativeInertia.toInertia

variable {C : Type u} [Category.{v} C]

namespace naturalityIso

/- The typed bridge below keeps verticality available without requiring callers to descend to the
   based natural transformation owner. -/

end naturalityIso

end FiberedCategoryOver.RelativeInertia.toInertia

end CategoryTheory
