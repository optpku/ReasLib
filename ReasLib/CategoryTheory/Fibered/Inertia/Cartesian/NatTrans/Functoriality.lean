/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.NatTrans.Computations

/-!
# Local-functor and isomorphism computations for cartesian inertia

This leaf records the hom-functor and hom-isomorphism projections of the bundled cartesian
inertia action.
-/

@[expose] public section

universe u v uS vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

namespace mapFunctor

end mapFunctor

namespace mapIso

end mapIso

end FiberedCategoryOver.Inertia

end CategoryTheory
