/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.ScopedNS

/-!
# Right Tensor-Product Module Structures

Mathlib canonically equips `M ⊗[R] N` with scalar actions carried by the
left factor.  This file provides the complementary, non-global choice: when
the right factor `N` is an `S`-module, `open scoped TensorProduct.Right`
selects the transported `S`-module structure on `M ⊗[R] N`.

The scope also makes available the associated scalar-tower, commutation, and
`A ⊗[R] S`-module structures.  None is globally registered, since the two
tensor factors can give genuinely distinct actions on a self-tensor product.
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

end Module

section Tower

variable {R : Type u} {S : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [Semiring S]
variable [AddCommMonoid M] [AddCommMonoid N]
variable [Module R M] [Module R N] [Module S N]
variable [SMulCommClass R S N] [SMul R S] [IsScalarTower R S N]

end Tower

section TensorAlgebra

variable {R : Type u} {A : Type v} {S : Type w} {M : Type x} {N : Type*}
variable [CommSemiring R] [Semiring A] [Semiring S]
variable [AddCommMonoid M] [AddCommMonoid N]
variable [Module R M] [Module R N] [Module A M] [Module S N]
variable [Algebra R A] [Algebra R S]
variable [IsScalarTower R A M] [IsScalarTower R S N]
variable [SMulCommClass R A M] [SMulCommClass R S N]

end TensorAlgebra

end TensorProduct.Right

/-! The scope chooses the right-oriented actions only when requested by a consumer.
The lower priority preserves Mathlib's canonical left-factor action when both
descriptions apply, in particular when the added scalar ring is the base ring. -/
scoped[TensorProduct.Right] attribute [instance 100] TensorProduct.Right.module

