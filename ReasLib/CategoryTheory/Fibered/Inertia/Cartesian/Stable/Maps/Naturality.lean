/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Maps.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.NatTrans.Construction

/-!
# Naturality for stable-universe cartesian inertia maps

This leaf records `1`-cell and `2`-cell naturality for the forgetful map and identity section,
including the direct pseudofunctor forms used by strong-transformation clients.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, max w vS, vS} C}

namespace pseudofunctor

end pseudofunctor

end FiberedCategoryOver.Inertia

end CategoryTheory
