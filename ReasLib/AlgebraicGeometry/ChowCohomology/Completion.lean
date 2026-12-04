/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology
public import ReasLib.AlgebraicGeometry.BivariantClass.OpenRestriction.Completion

/-!
# Background for completed Chow cohomology

This module re-exports operational Chow cohomology and the bivariant
open-restriction completion module. These imports provide the graded
Chow setting for working with families of classes in nonnegative degrees.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped DirectSum

noncomputable section

universe u v

namespace AlgebraicGeometry.ChowCohomology.Nonnegative

variable {S X : Scheme.{u}} (delta : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction delta] [LocallyOfFiniteType p]

end AlgebraicGeometry.ChowCohomology.Nonnegative

namespace AlgebraicGeometry.ChowCohomology

end AlgebraicGeometry.ChowCohomology
