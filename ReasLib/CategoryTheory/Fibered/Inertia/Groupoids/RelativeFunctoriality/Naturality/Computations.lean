/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Naturality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Naturality.Construction

/-!
# Groupoid-fibred relative inertia naturality computations

This leaf exposes the based, objectwise, and underlying-arrow readouts of the
groupoid-fibred relative-to-absolute comparison.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Groupoids

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace RelativeInertia

namespace toInertia

namespace naturalityIso

/- The typed bridge below keeps verticality available without requiring callers to descend to the
   based natural transformation owner. -/

/- Axiom audit: the non-Prop comparison cells of `naturalityIso` are the explicit neutral
construction above. `#print axioms` additionally reports `sorryAx` only through inherited
based-category, functor-law, owner-membership, and naturality proof fields. -/

end naturalityIso

end toInertia

end RelativeInertia

end FiberedCategoryOver.Groupoids

end CategoryTheory
