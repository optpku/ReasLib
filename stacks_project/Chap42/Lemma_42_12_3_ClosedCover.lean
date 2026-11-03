/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.ClosedCover

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup.ClosedCover

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
variable (Z₁ Z₂ : X.IdealSheafData) (k : ℤ)

/- Compatibility check for the signed intersection pushforward. -/

/- Compatibility check for evaluation of the signed intersection pushforward. -/

/- Compatibility check for the sum of the two ambient pushforwards. -/

/- Compatibility check for evaluation of the sum of ambient pushforwards. -/

/- Compatibility check for the zero-composite law. -/

/- Compatibility check for the closed-cover short complex. -/

/- Compatibility check for the first arrow of the closed-cover short complex. -/

/- Compatibility check for the second arrow of the closed-cover short complex. -/

/- Compatibility check for exactness and right surjectivity of the closed-cover complex. -/

end AlgebraicGeometry.CycleGroup.ClosedCover
