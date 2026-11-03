/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.FlatBaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion

@[expose] public section

open CategoryTheory
open ModuleCat
open ModuleCat.IdealPower
open ModuleCat.IdealPower.DerivedBaseChange

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A B : Type u} [CommRing A] [CommRing B]

end CategoryTheory.DerivedCategory.LocalCohomology
