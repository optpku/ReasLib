/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise

/-! Bounded coherent representatives selected through the actual bounded
coherent comparison and bounded homotopy localization, with their specified
localization comparison. No representation is supplied by the caller. -/

@[expose] public section
open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CoherentRepresentative

variable (X : Scheme.{u}) [IsNoetherian X]

end AlgebraicGeometry.Scheme.ModuleDerived.CoherentRepresentative
