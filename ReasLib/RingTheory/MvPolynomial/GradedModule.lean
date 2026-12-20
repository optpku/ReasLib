/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import ReasLib.Algebra.Module.Rees
public import ReasLib.RingTheory.MvPolynomial.StandardGrading

/-!
# Graded polynomial modules

Given an `R`-module `M`, `MvPolynomial.GradedModule` is the direct sum over
all degrees of the tensor product of the corresponding homogeneous polynomial
submodule with `M`. The map `MvPolynomial.GradedModule.of` inserts a tensor into
its summand, and `MvPolynomial.GradedModule.grade` is the range of that insertion.
-/

@[expose] public section

noncomputable section

set_option backward.privateInPublic true

open scoped TensorProduct

universe u v w

namespace MvPolynomial

/-- The naturally graded polynomial module with coefficients in `M`; its degree-`n`
component is the tensor of homogeneous polynomials of degree `n` with `M`. -/
abbrev GradedModule (σ : Type u) (R : Type v) [CommRing R] (M : Type w)
    [AddCommGroup M] [Module R M] : Type (max u v w) :=
  DirectSum ℕ (fun n ↦ standardGrading σ R n ⊗[R] M)

namespace GradedModule

variable {σ : Type u} {R : Type v} [CommRing R]
variable {M : Type w} [AddCommGroup M] [Module R M]

/-- Insert a homogeneous polynomial tensor into its degree in the graded polynomial module. -/
def of (σ : Type u) (R : Type v) (M : Type w) [CommRing R]
    [AddCommGroup M] [Module R M] (n : ℕ) :
    (standardGrading σ R n ⊗[R] M) →ₗ[R] GradedModule σ R M :=
  DirectSum.lof R ℕ (fun d ↦ standardGrading σ R d ⊗[R] M) n

/-- The degree-`n` submodule of a graded polynomial module. -/
def grade (σ : Type u) (R : Type v) (M : Type w) [CommRing R]
    [AddCommGroup M] [Module R M] (n : ℕ) : Submodule R (GradedModule σ R M) :=
  LinearMap.range (of σ R M n)

/-- Homogeneous polynomial evaluation acts on coefficient tensors by scalar multiplication. -/
private def evaluationTensor (I : Ideal R) (f : σ → I) (n : ℕ) :
    (standardGrading σ R n ⊗[R] M) →ₗ[R] M :=
  TensorProduct.lift ((LinearMap.lsmul R M).comp
    ((MvPolynomial.aeval (fun i ↦ (f i : R))).toLinearMap.comp
      (standardGrading σ R n).subtype))

end GradedModule
end MvPolynomial
