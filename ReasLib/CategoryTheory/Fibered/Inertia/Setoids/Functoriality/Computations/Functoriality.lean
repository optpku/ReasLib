/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Functoriality.Computations.TwoCell

/-!
# Hom-functor and isomorphism computations for typed setoid-fibred inertia

This leaf records the local hom functor and its action on isomorphisms,
including component-level readouts.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Setoids.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Setoids.{u, v, w, vS} C}

namespace mapFunctor

end mapFunctor

namespace mapIso

end mapIso

end FiberedCategoryOver.Setoids.Inertia

end CategoryTheory
