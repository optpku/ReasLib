/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Cech
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.ScalarExtension
public import ReasLib.CategoryTheory.Adjunction.BaseChange

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology.BaseChange

open ModuleCat.IdealPower.DerivedBaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

end CategoryTheory.DerivedCategory.LocalCohomology.BaseChange

namespace CategoryTheory.DerivedCategory.LocalCohomology

open BaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

end CategoryTheory.DerivedCategory.LocalCohomology
