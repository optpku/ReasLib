/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra.Decomposition
public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Homogeneous projections and descent on exterior powers

`ModuleCat.exteriorPower.homogeneousProjection` uses the graded direct-sum
decomposition of the exterior algebra to extract its degree-`n` component.
Given a surjective induced map on degree-`n` exterior powers,
`ModuleCat.exteriorPower.descOfSurjective` factors a linear map through that
surjection when it vanishes on the kernel.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u v w

namespace ModuleCat.exteriorPower

variable {R : Type u} [CommRing R]

/-- Projection of an exterior algebra onto its homogeneous component of degree `n`. -/
noncomputable def homogeneousProjection (M : ModuleCat.{v} R) (n : ℕ) :
    ExteriorAlgebra R M →ₗ[R] M.exteriorPower n :=
  (DirectSum.component R ℕ (fun i : ℕ ↦ M.exteriorPower i) n).comp
    (DirectSum.decomposeLinearEquiv (fun i : ℕ ↦ ⋀[R]^i M)).toLinearMap

/-- Descend a linear map through a surjective map on an exterior power. -/
noncomputable def descOfSurjective {M Q : ModuleCat.{v} R} {P : ModuleCat.{w} R}
    (q : M ⟶ Q) (n : ℕ)
    (hq : Function.Surjective (ModuleCat.exteriorPower.map q n))
    (f : M.exteriorPower n →ₗ[R] P)
    (hker : LinearMap.ker (ModuleCat.exteriorPower.map q n).hom ≤ LinearMap.ker f) :
    Q.exteriorPower n →ₗ[R] P :=
  (LinearMap.ker (ModuleCat.exteriorPower.map q n).hom).liftQ f hker |>.comp
    (((ModuleCat.exteriorPower.map q n).hom.quotKerEquivOfSurjective hq).symm.toLinearMap)

end ModuleCat.exteriorPower

end
