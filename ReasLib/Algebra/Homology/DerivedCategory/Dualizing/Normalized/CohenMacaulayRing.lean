/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.DualizingModule
public import ReasLib.CategoryTheory.DerivedCategory.Concentrated.Basic
public import ReasLib.RingTheory.CohenMacaulay.Maximal

/-!
# Imports for normalized dualizing complexes over Cohen–Macaulay rings

This module gathers the dualizing-module API, the derived subcategory of
objects with cohomology concentrated in one degree, and the maximal
Cohen–Macaulay condition on modules over local Noetherian rings.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end
