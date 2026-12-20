/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication of exterior powers in `ModuleCat`

The internal grading of `ExteriorAlgebra R M` supplies heterogeneous multiplication
`Λ^n(M) × Λ^m(M) → Λ^(n + m)(M)`.  This file bundles it as a morphism from the tensor
product and records the API needed by graded algebras and Koszul complexes.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v

namespace ModuleCat.exteriorPower

variable {R : Type u} [CommRing R]

/-- Heterogeneous multiplication between two degrees of the exterior algebra. -/
def gradedMulFun (M : ModuleCat.{v} R) {n m : ℕ}
    (x : M.exteriorPower n) (y : M.exteriorPower m) :
    M.exteriorPower (n + m) :=
  @GradedMonoid.GMul.mul ℕ (fun i ↦ ⋀[R]^i M) _ _ _ _ x y

/-- The linear degree-zero unit of exterior-power multiplication, available independently of
the universe restriction on Mathlib's monoidal structure for `ModuleCat`. -/
@[stacks 01CF "universe-general degree-zero exterior unit"]
noncomputable def oneLinear (M : ModuleCat.{v} R) :
    R →ₗ[R] M.exteriorPower 0 :=
  (exteriorPower.zeroEquiv R M).symm.toLinearMap

/-- The degree-zero unit of exterior-power multiplication in the same-universe monoidal
category supported by Mathlib. -/
@[stacks 01CF "degree-zero unit for exterior multiplication"]
noncomputable def one (M : ModuleCat.{u} R) :
    𝟙_ (ModuleCat.{u} R) ⟶ M.exteriorPower 0 :=
  ModuleCat.ofHom (oneLinear M)

/-- The Koszul sign acting on the product of degrees `n` and `m`. -/
noncomputable def koszulSignHom (M : ModuleCat.{v} R) (n m : ℕ) :
    M.exteriorPower (n + m) ⟶ M.exteriorPower (n + m) :=
  ModuleCat.ofHom (((-1 : R) ^ (n * m)) •
    (LinearMap.id : M.exteriorPower (n + m) →ₗ[R] M.exteriorPower (n + m)))

end ModuleCat.exteriorPower

