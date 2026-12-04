/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.DerivedAnnihilator
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.DerivedFiniteness
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing

/-!
# Imports for finiteness of derived sections with support

This module gathers imports for finite presentation, bounded derived categories
with cohomology in a prescribed class, and local cohomology and localization
with support. It also re-exports dualizing complexes over Noetherian rings in a
chosen closed monoidal presentation.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.Plus
open CategoryTheory.DerivedCategory.LocalizationAtPrime
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

end CategoryTheory.ModuleCat.SupportedOn
