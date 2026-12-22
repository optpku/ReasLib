/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import ReasLib.LinearAlgebra.TensorPower.Insertion.Slots

/-!
# Symmetric-power relations from tensor-slot insertion

This leaf owns the commutator presentation of symmetric powers.  Its
subtraction-bearing assumptions do not leak into the common slot API.

@stack 00DP
-/

@[expose] public section

open scoped TensorProduct
open PiTensorProduct

universe u v w

namespace TensorPower.Insertion.Symmetric

section Relations

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {I : Type w}

/-- The commutator relation map attached to a family of generators. -/
@[stacks 00DP "canonical symmetric commutator relation map"]
noncomputable def commutatorMap (n : ℕ) (x : I → M) :
    (Fin.StrictUpperTriangle n × I × I) → ⨂[R]^(n - 2) M →ₗ[R] ⨂[R]^n M
  | ⟨p, i₁, i₂⟩ =>
      twoSlotMap n p (x i₁) (x i₂) - twoSlotMap n p (x i₂) (x i₁)

/-- The direct-sum source for the symmetric relation map. -/
@[stacks 00DP "canonical symmetric relation source"]
abbrev Source (R : Type u) (M : Type v) (n : ℕ) (I : Type w)
    [CommRing R] [AddCommGroup M] [Module R M] :=
  (Fin.StrictUpperTriangle n × I × I) →₀ ⨂[R]^(n - 2) M

/-- The family-level symmetric relation map. -/
@[stacks 00DP]
noncomputable def relationMap (n : ℕ) (x : I → M) :
    Source R M n I →ₗ[R] ⨂[R]^n M :=
  Finsupp.lsum R (fun a ↦ commutatorMap n x a)

/-- The symmetric relation map on one commutator summand. -/
@[simp]
theorem relationMap_single (n : ℕ) (x : I → M)
    (p : Fin.StrictUpperTriangle n) (i₁ i₂ : I) (z : ⨂[R]^(n - 2) M) :
    relationMap n x (Finsupp.single (p, i₁, i₂) z) =
      twoSlotMap n p (x i₁) (x i₂) z -
        twoSlotMap n p (x i₂) (x i₁) z := by
  simp [relationMap, commutatorMap]

end Relations

section Kernel

variable {R : Type} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {I : Type w}

end Kernel

end TensorPower.Insertion.Symmetric
