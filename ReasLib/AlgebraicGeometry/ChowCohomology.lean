/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Reindex
public import Mathlib.Algebra.DirectSum.Ring

/-!
# Imports for operational Chow cohomology

This module re-exports the bivariant restriction module, reindexing of
relative Chow groups along equal grading indices, and ring constructions
for direct sums. The relative grading uses the dimension function induced
from the base scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology

variable {S X : Scheme.{u}} (delta : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction delta] [LocallyOfFiniteType p]

end AlgebraicGeometry.ChowCohomology
