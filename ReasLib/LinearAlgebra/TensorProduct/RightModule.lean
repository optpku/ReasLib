/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/FiniteStability.lean
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.ScopedNS
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Right Tensor-Product Module Structures

Mathlib canonically equips `M ⊗[R] N` with scalar actions carried by the
left factor. When the right factor `N` is an `S`-module, `open scoped TensorProduct.Right`
selects the transported `S`-module structure on `M ⊗[R] N`.

The scope also provides scalar towers and commutation of the two actions.
The two tensor factors can give distinct actions on a self-tensor product.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct.Right

universe u v w x

section Module

variable {R : Type u} {S : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [Semiring S]
variable [AddCommMonoid M] [AddCommMonoid N]
variable [Module R M] [Module R N] [Module S N]
variable [SMulCommClass R S N]

/-- The `S`-module structure on `M ⊗[R] N` induced by the right factor. -/
abbrev module : Module S (M ⊗[R] N) :=
  (TensorProduct.comm R M N).toAddEquiv.module S

scoped[TensorProduct.Right] attribute [instance 100] TensorProduct.Right.module

/-- The action transported along symmetry acts on the second factor. -/
@[simp] theorem smul_tmul (s : S) (m : M) (n : N) :
    s • (m ⊗ₜ[R] n) = m ⊗ₜ[R] (s • n) := by
  change (TensorProduct.comm R M N).symm (s • TensorProduct.comm R M N (m ⊗ₜ[R] n)) = _
  simp [TensorProduct.smul_tmul']

end Module

section Tower

variable {R : Type u} {S : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [Semiring S]
variable [AddCommMonoid M] [AddCommMonoid N]
variable [Module R M] [Module R N] [Module S N]
variable [SMulCommClass R S N] [Algebra R S] [IsScalarTower R S N]

/-- The right factor action extends the base scalar action. -/
theorem isScalarTower : IsScalarTower R S (M ⊗[R] N) :=
  (TensorProduct.comm R M N).isScalarTower (A := S)

end Tower

section TensorAlgebra

variable {R : Type u} {A : Type v} {S : Type w} {M : Type x} {N : Type*}
variable [CommSemiring R] [Semiring A] [Semiring S]
variable [AddCommMonoid M] [AddCommMonoid N]
variable [Module R M] [Module R N] [Module A M] [Module S N]
variable [SMulCommClass R A M] [SMulCommClass R S N]

/-- The actions on opposite factors commute. -/
theorem smulCommClass : SMulCommClass A S (M ⊗[R] N) where
  smul_comm a s x := by
    induction x with
    | tmul m n => simp [TensorProduct.smul_tmul']
    | add u v hu hv => simp only [smul_add, hu, hv]

end TensorAlgebra

end TensorProduct.Right

/-! The scope chooses the right-oriented actions only when requested by a consumer.
The lower priority preserves Mathlib's canonical left-factor action when both
descriptions apply, in particular when the added scalar ring is the base ring. -/
scoped[TensorProduct.Right] attribute [instance 100] TensorProduct.Right.isScalarTower TensorProduct.Right.smulCommClass
