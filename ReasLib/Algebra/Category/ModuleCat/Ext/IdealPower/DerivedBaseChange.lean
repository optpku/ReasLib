/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatBaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.FlatBaseChange.Hom

/-!
# Flat base change for Ext and ideal-power torsion

This module re-exports the maps on Ext induced by flat extension of scalars
and the comparison maps from the extension–restriction adjunction. It also
brings into scope the derived category of modules with ideal-power-torsion
cohomology, the Čech construction for local cohomology, and the transport of
shifted morphisms by functors that commute with shifts.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.Ext.IdealPower.DerivedBaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

end CategoryTheory.ModuleCat.Ext.IdealPower.DerivedBaseChange
