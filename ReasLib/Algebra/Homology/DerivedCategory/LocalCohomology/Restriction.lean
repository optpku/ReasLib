/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.FlatBaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion

/-!
# Restriction of scalars and ideal-power torsion

This module re-exports the full subcategory of derived modules whose cohomology
is power torsion for a fixed ideal, together with its inclusion into the
ambient derived category. It also exposes the infrastructure for restricting
the derived extension and restriction of scalars adjunction to such
subcategories under flat base change.
-/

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
