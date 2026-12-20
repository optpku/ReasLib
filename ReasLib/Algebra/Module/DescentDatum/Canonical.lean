/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.LinearAlgebra.TensorProduct.RightModule

/-!
# The canonical module descent datum

An `R`-module determines descent data on its scalar extension to `A`. The
comparison interchanges the first scalar factor with the original module.
-/

@[expose] public section

noncomputable section

open CategoryTheory ModuleCat
open scoped ChangeOfRings TensorProduct TensorProduct.Right

namespace Module.DescentDatum

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- Commuting the tensor factors identifies the right-oriented scalar extension
`M ⊗[R] A` with `ModuleCat.extendScalars (algebraMap R A) M`. -/
noncomputable def canonicalModuleIso (M : ModuleCat.{u} R) :
    ModuleCat.of A (M ⊗[R] A) ≅
      (ModuleCat.extendScalars (algebraMap R A)).obj M :=
  let restrictedA :=
    (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)
  let scalarIso : A ≃ₗ[R] restrictedA :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r a ↦ Algebra.smul_def r a }
  let e : M ⊗[R] A ≃ₗ[R] restrictedA ⊗[R] M :=
    TensorProduct.comm R M A ≪≫ₗ
      TensorProduct.congr scalarIso (LinearEquiv.refl R M)
  let eA : M ⊗[R] A ≃ₗ[A]
      (ModuleCat.extendScalars (algebraMap R A)).obj M :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := by
        let e' : M ⊗[R] A ≃+
            (ModuleCat.extendScalars (algebraMap R A)).obj M := e.toAddEquiv
        intro a x
        change e' (a • x) = a • e' x
        refine TensorProduct.inductionOn
          (motive := fun y => e' (a • y) = a • e' y) x ?_ ?_
        · intro m b
          rfl
        · intro x y hx hy
          simp only [smul_add, map_add, hx, hy] }
  eA.toModuleIso

/-- The normalization isomorphism sends `m ⊗ₜ a` to `a ⊗ₜ m`. -/
theorem canonicalModuleIso_hom_tmul (M : ModuleCat.{u} R) (m : M) (a : A) :
    (canonicalModuleIso R A M).hom (m ⊗ₜ[R] a) =
      a ⊗ₜ[R, algebraMap R A] m := rfl

end Module.DescentDatum
