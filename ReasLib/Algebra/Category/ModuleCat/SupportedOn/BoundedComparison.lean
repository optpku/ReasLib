/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Derived
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison.Plus

/-!
# Bounded-below derived comparison imports for prescribed support

This module brings together the full subcategory of modules supported on a subset
of the prime spectrum and the bounded-below derived comparison framework. That
framework concerns the relation between the derived category of a weak Serre
subcategory and complexes in the ambient derived category with cohomology in
that subcategory.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end CategoryTheory.ModuleCat.SupportedOn
