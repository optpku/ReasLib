/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.RestrictScalars

/-!
# Restriction of Scalars for Indexed Tensor Products

The codomain uses Mathlib's `RestrictScalars` alias.  Consequently callers do
not need to install a competing module action on the raw tensor product.

The API is indexed by an arbitrary nonempty type and an arbitrary family of
linear maps; tensor powers are the constant-family specialization.

@stack 0H1C
-/

@[expose] public section

open scoped TensorProduct

namespace PiTensorProduct

universe uι uR uS uM uN

variable {ι : Type uι}
variable {R : Type uR} {S : Type uS}
variable [CommSemiring R] [CommSemiring S] [Algebra R S]
variable {M : ι → Type uM} {N : ι → Type uN}
variable [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
variable [∀ i, AddCommMonoid (N i)] [∀ i, Module S (N i)]
variable [∀ i, Module R (N i)] [∀ i, IsScalarTower R S (N i)]

/-- The indexed tensor-product map induced by an `R`-linear family into
`S`-modules, with the target viewed through the canonical restriction of
scalars. -/
@[stacks 0H1C "indexed tensor-product scalar restriction"]
noncomputable def restrictScalarsMap (f : ∀ i, M i →ₗ[R] N i) :
    (⨂[R] i, M i) →ₗ[R] RestrictScalars R S (⨂[S] i, N i) := by
  exact PiTensorProduct.lift
    (({ toFun := PiTensorProduct.tprod S
        map_update_add' := by
          intro _ m i x y
          exact (PiTensorProduct.tprod S).map_update_add m i x y
        map_update_smul' := by
          intro _ m i r x
          change PiTensorProduct.tprod S (Function.update m i (r • x)) =
            algebraMap R S r • PiTensorProduct.tprod S (Function.update m i x)
          rw [← IsScalarTower.algebraMap_smul S r x]
          exact (PiTensorProduct.tprod S).map_update_smul m i (algebraMap R S r) x } :
      MultilinearMap R N (RestrictScalars R S (⨂[S] i, N i))).compLinearMap f)

namespace RestrictScalars

section Bundled

variable {M : ι → Type uM} {N : ι → Type uN}
variable [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
variable [∀ i, AddCommMonoid (N i)] [∀ i, Module S (N i)]

/-- The indexed tensor-product map induced by a family whose codomains are
already bundled as canonical restrictions of scalars.

Unlike `PiTensorProduct.restrictScalarsMap`, this is the structure-minimal
entry point: no second module action or scalar-tower instance is required on
the raw target carriers. -/
@[stacks 0H1C "bundled indexed tensor-product scalar restriction"]
noncomputable def map
    (f : ∀ i, M i →ₗ[R] _root_.RestrictScalars R S (N i)) :
    (⨂[R] i, M i) →ₗ[R] _root_.RestrictScalars R S (⨂[S] i, N i) := by
  -- Local instance justification (defeq pin): the tensor adapter requires the original S-actions on the restricted target aliases.
  letI : ∀ i, Module S (_root_.RestrictScalars R S (N i)) :=
    fun i ↦ _root_.RestrictScalars.moduleOrig R S (N i)
  exact PiTensorProduct.restrictScalarsMap (R := R) (S := S)
    (N := fun i ↦ _root_.RestrictScalars R S (N i)) f

end Bundled

end RestrictScalars

section ScalarTower

variable {P : ι → Type uM}
variable [∀ i, AddCommMonoid (P i)]
variable [∀ i, Module R (P i)] [∀ i, Module S (P i)]
variable [∀ i, IsScalarTower R S (P i)]

/-- The canonical comparison from an indexed tensor product over `R` to the
same indexed tensor product over `S`. -/
@[stacks 0H1C "tensor-power scalar-restriction comparison"]
noncomputable def scalarTowerMap :
    (⨂[R] i, P i) →ₗ[R] RestrictScalars R S (⨂[S] i, P i) :=
  restrictScalarsMap (R := R) (S := S) (fun _ ↦ LinearMap.id)

end ScalarTower

end PiTensorProduct
