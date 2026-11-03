/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived-complete restriction equivalences

Restriction of scalars carries objects complete for `I.map σ` to objects complete for `I`.
This leaf owns the resulting functor between the derived-complete full subcategories and the flat
quotient criterion which makes it an equivalence.

@stack 0925
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace DerivedCategory.DerivedComplete.Restriction

variable {A B : Type u} [CommRing A] [CommRing B]

end DerivedCategory.DerivedComplete.Restriction
