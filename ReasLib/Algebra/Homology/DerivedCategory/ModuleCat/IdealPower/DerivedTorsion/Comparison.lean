/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.DerivedTorsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison

/-!
# Derived torsion and torsion cohomology

This module re-exports the derived ideal-power torsion construction and the inclusion
of the full subcategory of derived modules with ideal-power-torsion cohomology. It also
re-exports the general comparison from the derived category of a weak Serre subcategory
to the full subcategory defined by cohomology in that class.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

variable [IsNoetherianRing A]

end CategoryTheory.DerivedCategory.LocalCohomology
