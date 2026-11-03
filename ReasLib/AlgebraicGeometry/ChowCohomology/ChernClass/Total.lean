/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.FixedRank

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass

variable {S X : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ)
variable [IsDimensionFunction δ] (p : X ⟶ S) [LocallyOfFiniteType p]
variable (E : X.Modules) (r : ℕ)
variable [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]

end AlgebraicGeometry.ChernClass
