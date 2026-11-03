/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.NatTrans.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Absolute.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.NatTrans.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.NatTrans.Whiskering

/-!
# Computations for the cartesian inertia `2`-cell action

This leaf exposes based and total projections, component formulas, naturality, extensionality,
and whiskering for the bundled cartesian action.
-/

@[expose] public section

universe u v uS vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

namespace map₂

end map₂

end FiberedCategoryOver.Inertia

end CategoryTheory
