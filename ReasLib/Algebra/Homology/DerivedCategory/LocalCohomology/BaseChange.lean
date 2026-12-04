/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Cech
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.ScalarExtension
public import ReasLib.CategoryTheory.Adjunction.BaseChange

/-!
# Base change and local cohomology

This module reexports the extended Čech complex framework for local cohomology alongside
derived scalar extension for ideal-power torsion. It also makes available the objectwise
right mate of a square of left adjoints, the categorical construction for base-change maps.
-/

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
