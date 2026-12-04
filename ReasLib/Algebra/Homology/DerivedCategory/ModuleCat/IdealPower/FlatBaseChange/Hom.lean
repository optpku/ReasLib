/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.BaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.FlatBaseChange
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Functor

/-!
# Shifted Hom and flat base change for ideal-power torsion

This module re-exports the base-change frameworks for local cohomology and for
derived categories with ideal-power-torsion cohomology. It also exposes the
module-valued shifted Hom bifunctor and the maps on shifted morphisms induced
by functors that commute with shifts.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPower.DerivedBaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

end CategoryTheory.ModuleCat.IdealPower.DerivedBaseChange
