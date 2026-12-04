/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology
public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.FlatPullback
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.FirstChern.Relative

/-!
# First Chern class imports for operational Chow cohomology

This module re-exports operational Chow cohomology and the Chow group
interfaces for intersection by the first Chern class of an invertible
module. The imports cover compatibility with flat pullback and with
zero-scheme Gysin homomorphisms on relative Chow groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

end AlgebraicGeometry.ChowCohomology
