/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Scalar extension and ideal-power-torsion cohomology

This module re-exports the full subcategory of derived modules with
ideal-power-torsion cohomology and the adjunction between derived extension
and restriction of scalars. It also exposes the construction that restricts a
functor to full subcategories when it preserves the required object property.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPower.DerivedBaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

end CategoryTheory.ModuleCat.IdealPower.DerivedBaseChange
