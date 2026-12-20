/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Determinant
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.GradedProjection
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Projection from the determinant to an exterior power

For a module over a commutative ring, `ModuleCat.Determinant.topHom` maps
the determinant submodule to the exterior power of a chosen degree. It
composes the inclusion into the exterior algebra with the homogeneous
projection to that degree.
-/

@[expose] public section

open scoped Module.Determinant

noncomputable section

universe u v

namespace ModuleCat.Determinant

variable {R : Type u} [CommRing R]

/-- Projection from the determinant submodule to a chosen exterior degree. -/
noncomputable def topHom (M : ModuleCat.{v} R) (n : ℕ) :
    det[R](M) →ₗ[R] M.exteriorPower n :=
  (ModuleCat.exteriorPower.homogeneousProjection M n).comp
    (Module.Determinant.ι R M)

end ModuleCat.Determinant

end
