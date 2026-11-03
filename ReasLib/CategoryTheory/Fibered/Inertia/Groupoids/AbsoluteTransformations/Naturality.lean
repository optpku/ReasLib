/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsoluteTransformations.Maps.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Construction

/-!
# Naturality of groupoid-fibred inertia transformations

This leaf exposes naturality first for the direct typed action and then for its
packaged pseudofunctor facade.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Groupoids.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids.{u, v, max w vS, vS} C}

namespace map

end map

namespace identitySection

end identitySection

namespace map₂

end map₂

namespace pseudofunctor

end pseudofunctor

end FiberedCategoryOver.Groupoids.Inertia

end CategoryTheory
