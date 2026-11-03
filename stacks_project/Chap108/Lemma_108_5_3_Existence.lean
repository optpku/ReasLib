/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver.ValuativeCriterion

/-!
# Compatibility names for the valuative criterion on scheme presheaves
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

/-- A valuative test for a presheaf on schemes over `B`. -/
abbrev ValuativeCommSq {S : Scheme.{u}} {B : AlgebraicSpace S}
    (F : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)) := SchemeOver.ValuativeCommSq F

end AlgebraicGeometry.AlgebraicSpace.Quot

/- The generic existence criterion quantifies over all valuative tests and
allows dominating extensions with a lift of the generic point. -/

