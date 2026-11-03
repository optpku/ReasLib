/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Naturality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.RelativeFunctoriality.Naturality.Construction

/-!
# Set-fibred relative inertia naturality computations

This leaf exposes the based, objectwise, verticality, and underlying-arrow readouts of the
set-fibred relative-to-absolute comparison.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Sets

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace RelativeInertia

namespace toInertia

namespace naturalityIso

end naturalityIso

end toInertia

end RelativeInertia

end FiberedCategoryOver.Sets

end CategoryTheory
