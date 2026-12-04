/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.BaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.DerivedTorsion.Comparison

/-!
# Base change and derived torsion for local cohomology

This module reexports the Čech framework for local cohomology and the derived
scalar-extension and adjunction tools for base change. It also reexports derived
ideal-power torsion and the comparison tools for taking cohomology in a
subcategory.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.CechCompletion
open CategoryTheory.DerivedCategory.LocalCohomology.BaseChange

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A B : Type u} [CommRing A] [CommRing B]
  [IsNoetherianRing A] [IsNoetherianRing B]

end CategoryTheory.DerivedCategory.LocalCohomology
