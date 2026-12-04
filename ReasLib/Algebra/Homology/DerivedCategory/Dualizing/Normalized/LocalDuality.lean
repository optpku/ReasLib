/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.InternalHom
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.LocalCohomology
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Local duality for normalized dualizing complexes

This module gathers the ingredients for local duality. It re-exports the
comparison of derived Hom for completed objects and local cohomology objects,
the normalized dualizing complex setup for local cohomology, and the
identification of cohomology of derived completion with ordinary adic
completion of finite cohomology modules over a Noetherian ring.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex
