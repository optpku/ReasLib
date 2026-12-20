/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The Eilenberg–Watts comparison for modules

Let `R` be a commutative ring and `F` an additive, `R`-linear endofunctor on
`R`-modules. For each module `M`, the comparison map from `M ⊗[R] F(R)` to
`F(M)` sends `m ⊗ x` to `F(fₘ)(x)`, where `fₘ : R → M` sends `1` to `m`.

The file also records that tensoring on the right by a fixed module is
`R`-linear and preserves finite colimits and coproducts indexed in the module
universe.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The tensor-right functor is linear in its variable. -/
noncomputable def tensorRightLinear (N : ModuleCat.{u} R) :
    (tensorRight N).Linear R := inferInstance

/-- Tensoring on the right preserves finite colimits. -/
noncomputable def tensorRight_preservesFiniteColimits (N : ModuleCat.{u} R) :
    PreservesFiniteColimits (tensorRight N) := inferInstance

/-- Tensoring on the right preserves colimits indexed by any discrete type. -/
noncomputable def tensorRight_preservesColimitsOfShape_discrete (N : ModuleCat.{u} R)
    (I : Type u) : PreservesColimitsOfShape (Discrete I) (tensorRight N) := inferInstance

/-- The Eilenberg–Watts comparison component sends `m ⊗ x` to the image of `x`
under the morphism represented by `m`. -/
def tensorRightComparisonApp (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R)
    [F.Additive] [F.Linear R] (M : ModuleCat.{u} R) :
    (tensorRight (F.obj (of R R))).obj M ⟶ F.obj M :=
  ofHom (TensorProduct.lift
    ((homLinearEquiv (M := F.obj (of R R)) (N := F.obj M) (S := R)).toLinearMap ∘ₗ
      F.mapLinearMap R ∘ₗ (homLinearEquiv (M := of R R) (N := M) (S := R)).symm.toLinearMap ∘ₗ
      (LinearMap.lsmul R M).flip))

end ModuleCat
