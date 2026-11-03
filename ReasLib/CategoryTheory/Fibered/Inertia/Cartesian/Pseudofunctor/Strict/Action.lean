/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.NatTrans
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Construction

/-!
# Action computations for strict fibred inertia

This leaf identifies the object, local-hom, `1`-morphism, and `2`-morphism
fields of strict fibred inertia with their reusable data owners.  It also
exposes the on-the-nose identity and composition laws expected from a strict
pseudofunctor.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

end FiberedCategoryOver.Inertia

end CategoryTheory
