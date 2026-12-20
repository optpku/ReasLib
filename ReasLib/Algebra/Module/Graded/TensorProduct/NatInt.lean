/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Group.Action.NatInt

/-!
# Tensor products of integer-graded modules over a naturally graded ring

This file gives the tensor product of integer-graded modules its neutral total-degree carrier.
The pure additive construction depends only on `A`, the module gradings `ℳ` and `ℵ`, and the
degree.  The keyed surface `gradingFor A 𝒜 ℳ ℵ` exposes that same carrier to graded-ring
typeclass inference when balancing over `A` is required.

The decomposition map is explicit: first decompose both inputs over `ℤ`, collect bidegrees by
their sum, and then descend the resulting additive pairing through the `A`-balanced tensor
product.  Only balance and inverse laws are proof obligations.
-/

@[expose] public section

noncomputable section

open scoped DirectSum TensorProduct

universe uA uM uN uσ

namespace GradedModule.TensorProduct

variable (A : Type uA) [CommRing A]
variable {σ : Type uσ} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [gradedRing : GradedRing 𝒜]
variable {M : Type uM} [AddCommGroup M] [Module A M]
variable {N : Type uN} [AddCommGroup N] [Module A N]
variable (ℳ : ℤ → Submodule ℤ M) (ℵ : ℤ → Submodule ℤ N)
variable [gradedSMulM : SetLike.GradedSMul 𝒜 ℳ]
variable [gradedSMulN : SetLike.GradedSMul 𝒜 ℵ]

/-- Stacks `01MK`: the neutral total-degree carrier on `M ⊗[A] N`.

The component in degree `k` is spanned over `ℤ` by pure tensors of homogeneous elements whose
degrees add to `k`.  It is independent of any chosen grading of `A`; `gradingFor` supplies the
keyed instance surface when a compatible ring grading is in scope. -/
@[stacks 01MK "total grading on a tensor product"]
def grading (ℳ : ℤ → Submodule ℤ M) (ℵ : ℤ → Submodule ℤ N)
    (k : ℤ) : Submodule ℤ (M ⊗[A] N) :=
  Submodule.span ℤ {z | ∃ (i j : ℤ) (m : ℳ i) (n : ℵ j),
    i + j = k ∧ z = (m : M) ⊗ₜ[A] (n : N)}

set_option linter.unusedVariables false in
/-- Stacks `01MK`: the neutral tensor grading keyed by the chosen ring grading for instance
search.  Its carrier is definitionally `grading A ℳ ℵ`. -/
@[reducible, stacks 01MK "ring-grading-keyed tensor grading", nolint unusedArguments]
def gradingFor (𝒜 : ℕ → σ) (ℳ : ℤ → Submodule ℤ M)
    (ℵ : ℤ → Submodule ℤ N) : ℤ → Submodule ℤ (M ⊗[A] N) := grading A ℳ ℵ

variable [decompM : DirectSum.Decomposition ℳ]
variable [decompN : DirectSum.Decomposition ℵ]

/-- Decompose an unbalanced integer tensor into the direct sum of its input bidegrees. -/
@[stacks 01MK "raw tensor bidegree decomposition"]
def rawBigrade :
    (M ⊗[ℤ] N) →ₗ[ℤ]
      DirectSum (ℤ × ℤ) (fun pq ↦ ℳ pq.1 ⊗[ℤ] ℵ pq.2) :=
  (_root_.TensorProduct.directSum ℤ ℤ
      (fun p ↦ ℳ p) (fun q ↦ ℵ q)).toLinearMap.comp
    (_root_.TensorProduct.map
      (DirectSum.decomposeLinearEquiv ℳ).toLinearMap
      (DirectSum.decomposeLinearEquiv ℵ).toLinearMap)

include gradedRing gradedSMulM gradedSMulN

end GradedModule.TensorProduct

end
