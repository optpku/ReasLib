/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.Algebra.Category.ModuleCat.Monoidal.Universe
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import ReasLib.Algebra.Module.FinitePresentation.TensorProduct

/-!
# The tensor unit under extension of scalars

For a homomorphism `A →+* B` of commutative rings, `fpExtendScalars.εLinearEquiv`
identifies the tensor unit over `B` with the result of extending scalars on
the tensor unit over `A`. It uses the right unit isomorphism
`B ⊗[A] A ≃ₗ[B] B`, with universe lifts to accommodate rings in different
universes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Functor.Monoidal CategoryTheory.MonoidalCategory TensorProduct

universe u v

namespace ModuleCat

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B]

/-- The unit comparison for extension of scalars on the tensor unit. -/
noncomputable def fpExtendScalars.εLinearEquiv (φ : A →+* B) :
    ULift.{u, v} B ≃ₗ[B] (extendScalars φ).obj (of A (ULift.{v, u} A)) :=
  -- Local instance justification (noncanonical choice): φ selects the algebra structure required by the tensor-unit comparison API.
  letI : Algebra A B := φ.toAlgebra
  -- Local instance justification (proof-local temporary data): the tensor-unit comparison requires the scalar-tower proof for the B-module restricted along φ.
  letI : IsScalarTower A B ((restrictScalars φ).obj (of B B)) :=
    IsScalarTower.of_algebraMap_smul fun a c => by
      rw [RingHom.algebraMap_toAlgebra]
      rfl
  (ULift.moduleEquiv : ULift.{u, v} B ≃ₗ[B] B).trans <|
    (AlgebraTensorModule.rid A B
        ((restrictScalars φ).obj (of B B))).symm.trans <|
      AlgebraTensorModule.congr
        (LinearEquiv.refl B ((restrictScalars φ).obj (of B B)))
        (ULift.moduleEquiv : ULift.{v, u} A ≃ₗ[A] A).symm

end ModuleCat
