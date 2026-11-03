/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Projections
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.NatTrans
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor.Computations
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Computations
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Pseudofunctor.Computations

/-!
# Action computations for fibred inertia

This leaf identifies the object, local-hom, `1`-morphism, and `2`-morphism
fields of the ordinary fibred-inertia pseudofunctor with their reusable data
owners.  Because this pseudofunctor is the ordinary view of a strict owner,
its identity and composition actions are also exposed on the nose.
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
