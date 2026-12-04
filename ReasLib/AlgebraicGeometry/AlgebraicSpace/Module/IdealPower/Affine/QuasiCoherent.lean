/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealPower.Affine

/-!
# Affine ideal powers for modules on algebraic spaces

This module re-exports the affine ideal-power framework for modules on algebraic spaces
over `Spec A`. It includes the construction of the closed immersion
`Spec (A ⧸ I) ⟶ Spec A` associated to an ideal `I` of `A`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology

end AlgebraicGeometry.AlgebraicSpace.Modules.IdealPowerCohomology
