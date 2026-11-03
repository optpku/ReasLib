/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.StrongTrans.Forget.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Maps.Computations
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Computations for the stable cartesian-inertia forgetful transformation

This leaf exposes the object component and the ambient based-natural-transformation
projections of the forgetful strong transformation.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Inertia.forget.strongTrans

variable {C : Type u} [Category.{v} C]

end FiberedCategoryOver.Inertia.forget.strongTrans

end CategoryTheory
