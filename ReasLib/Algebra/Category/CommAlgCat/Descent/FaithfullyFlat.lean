/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Descent.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Faithfully flat descent of commutative algebras

The descended algebra is the equalizer of a supplied algebra coaction and the unit map.
Its base change is identified with the original algebra using the actual inverse from
Mathlib's faithfully flat module descent. No representing scheme or effectiveness witness
is selected from an admitted existence statement.

The input coaction and its two laws are descent data. Applications must construct that
coaction from their own overlap maps; the reconstruction below supplies the descended data.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped TensorProduct
noncomputable section
universe u

namespace Algebra.FaithfullyFlatDescent

variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
variable [Algebra R S] [Algebra S B] [Algebra R B] [IsScalarTower R S B]

/-- The invariant subalgebra of an actual algebra coaction. -/
def invariants (a : B →ₐ[S] S ⊗[R] B) : Subalgebra R B :=
  AlgHom.equalizer (a.restrictScalars R) Algebra.TensorProduct.includeRight

/-- Restricting the algebra action along its structure map preserves the given scalar action. -/
def restrictionLinearEquiv : B ≃ₗ[R]
    (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S B) where
  toFun := fun b ↦ b
  invFun := fun b ↦ b
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r b := (IsScalarTower.algebraMap_smul S r b).symm

/-- The ordinary algebra tensor carrier is the module tensor carrier used by scalar extension. -/
def tensorCarrierEquiv : (S ⊗[R] B) ≃ₗ[R]
    (ModuleCat.restrictScalars (algebraMap R S)).obj
      ((extendRestrictScalarsAdj (algebraMap R S)).toComonad.obj (ModuleCat.of S B)) :=
  _root_.TensorProduct.congr
    (restrictionLinearEquiv (R := R) (S := S) (B := S))
    (restrictionLinearEquiv (R := R) (S := S) (B := B))

end Algebra.FaithfullyFlatDescent
