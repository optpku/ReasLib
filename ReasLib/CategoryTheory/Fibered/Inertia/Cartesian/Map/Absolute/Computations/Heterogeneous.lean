/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Absolute.Construction

/-!
# Computations for heterogeneous cartesian absolute-inertia maps

This leaf records the based and total projections of the heterogeneous cartesian map owner.
-/

@[expose] public section

universe u v uS vS uT vT uU vU w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace CartesianBasedFunctor.Inertia.map

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} {T : Type uT}
variable [Category.{vS} S] [Category.{vT} T]
variable {p : S ⥤ C} {q : T ⥤ C} [p.IsFibered]

end CartesianBasedFunctor.Inertia.map

end CategoryTheory
