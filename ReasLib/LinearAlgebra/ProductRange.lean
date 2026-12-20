/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Product ranges of linear maps

This module owns the elementary linear-algebra condition that an injective map into a binary
product has product-shaped range, together with its scalar-extension form.  It is independent of
the geometric applications that first use the condition.
@stack 0F7Z
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace LinearMap

section Semiring

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N₁ : Type v} [AddCommMonoid N₁] [Module R N₁]
variable {N₂ : Type v} [AddCommMonoid N₂] [Module R N₂]

/-- The base change of a pair-valued map, with the tensor product of the target product
identified with the product of the two base-changed targets. -/
abbrev baseChangePairMap (s : M →ₗ[R] N₁ × N₂) (B : Type w)
    [CommSemiring B] [Algebra R B] :
    B ⊗[R] M →ₗ[B] (B ⊗[R] N₁) × (B ⊗[R] N₂) :=
  (TensorProduct.prodRight R B B N₁ N₂).toLinearMap ∘ₗ s.baseChange B

/-- The range of `s` is the product of the ranges of its two coordinate maps. -/
def rangeIsProduct (s : M →ₗ[R] N₁ × N₂) : Prop :=
  LinearMap.range s =
    (LinearMap.range ((LinearMap.fst R N₁ N₂).comp s)).prod
      (LinearMap.range ((LinearMap.snd R N₁ N₂).comp s))

/-- An injective pair-valued map identifies its source with a product of submodules of its two
target factors.  This presentation retains the explicitly chosen submodules when they are useful
in a construction. -/
def identifiesWithProdSubmodules (s : M →ₗ[R] N₁ × N₂) : Prop :=
  ∃ P₁ : Submodule R N₁,
    ∃ P₂ : Submodule R N₂,
      Function.Injective s ∧ LinearMap.range s = P₁.prod P₂

end Semiring

section Ring

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N₁ : Type v} [AddCommGroup N₁] [Module R N₁]
variable {N₂ : Type v} [AddCommGroup N₂] [Module R N₂]

end Ring

section Semiring

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N₁ : Type v} [AddCommMonoid N₁] [Module R N₁]
variable {N₂ : Type v} [AddCommMonoid N₂] [Module R N₂]

/-- The base-changed pair map has product-shaped range. -/
def baseChangeRangeIsProduct (s : M →ₗ[R] N₁ × N₂) (B : Type w)
    [CommSemiring B] [Algebra R B] : Prop :=
  (baseChangePairMap s B).rangeIsProduct

/-- After base change, the pair-valued map identifies its source with a product of submodules of
the two base-changed target factors. -/
def baseChangeIdentifiesWithProdSubmodules (s : M →ₗ[R] N₁ × N₂) (B : Type w)
    [CommSemiring B] [Algebra R B] : Prop :=
  (baseChangePairMap s B).identifiesWithProdSubmodules

end Semiring

end LinearMap
