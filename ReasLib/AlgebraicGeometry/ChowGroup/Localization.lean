/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.CycleGroup.Localization

/-!
# Localization of Chow groups at an open subscheme

This file defines the fixed-degree Chow-group maps associated to an open subscheme and its
reduced closed complement, packages them as a short complex, and states its exactness.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup.Localization

end AlgebraicGeometry.CycleGroup.Localization

namespace AlgebraicGeometry.ChowGroup.Localization

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]

end AlgebraicGeometry.ChowGroup.Localization
