/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Finiteness
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded

/-!
# Finiteness and cohomology in derived categories

This module collects finite presentation of modules and finiteness results
for modules with support. It also re-exports the full subcategories of the
bounded-above, bounded-below, and bounded derived categories defined by
requiring cohomology in every degree to satisfy a specified object property.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.Plus.CohomologyIn
open scoped DerivedCategory.CohomologyIn

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

end CategoryTheory.ModuleCat.SupportedOn
