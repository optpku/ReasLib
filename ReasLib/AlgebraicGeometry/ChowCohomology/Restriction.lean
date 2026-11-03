/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology
public import Mathlib.Algebra.Algebra.Hom

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology

variable {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
variable {X Y Z : Scheme.{u}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
variable [LocallyOfFiniteType p] [LocallyOfFiniteType q]

end AlgebraicGeometry.ChowCohomology
