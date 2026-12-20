/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Inclusion of closed subschemes over a base

Given a morphism `f : Y ⟶ S` and ideal sheaf data `D₁` and `D₂` on
`Y`, `Scheme.IdealSheafData.inclusionIdeal` takes the infimum of the ideals
`J` on `S` for which `D₂ ≤ D₁ ⊔ J.comap f`. This inequality says that
the closed subscheme cut out by `D₁` after restriction to the closed
base defined by `J` lies in the closed subscheme cut out by `D₂`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The infimum of the ideals on the base whose pullbacks make the closed subscheme
defined by `D₁` contained in the closed subscheme defined by `D₂`. -/
def inclusionIdeal {Y S : Scheme.{u}} (D₁ D₂ : Y.IdealSheafData) (f : Y ⟶ S) :
    S.IdealSheafData :=
  sInf {J : S.IdealSheafData | D₂ ≤ D₁ ⊔ J.comap f}

end AlgebraicGeometry.Scheme.IdealSheafData
