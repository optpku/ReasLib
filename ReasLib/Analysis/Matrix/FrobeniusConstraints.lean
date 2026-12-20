/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.SymmetricFrobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Frobenius constraints on symmetric matrices

A finite family of real symmetric matrices defines a linear map sending
a symmetric matrix to its Frobenius inner products with that family.
Pulling back a singleton under this map gives an affine subspace.
Membership in it is equivalent to satisfying each prescribed
inner-product equation.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

open Matrix
open scoped RealSymmetricMatrixSpace

noncomputable section

variable {m n : ℕ}

/-- The linear map sending a real symmetric matrix `X` to the vector of Frobenius constraint values
`(⟪Aᵢ, X⟫_F)_i`. -/
@[expose] def realSymmetricMatrixConstraintMap
    (A : Fin m → ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun i ↦ innerₛₗ ℝ (A i))

/-- The `i`-th coordinate of the constraint map is the Frobenius pairing with `Aᵢ`. -/
@[simp] theorem realSymmetricMatrixConstraintMap_apply
    (A : Fin m → ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)))
    (X : ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))) (i : Fin m) :
    realSymmetricMatrixConstraintMap A X i = ⟪A i, X⟫_F :=
  rfl

/-- For real symmetric matrices `A₁, …, Aₘ ∈ 𝕊ⁿ` and `b ∈ ℝᵐ`, the associated
affine subspace is the affine subset of `𝕊ⁿ` cut out by the Frobenius inner-product equations
`⟨Aᵢ, X⟩_F = bᵢ` for all `i`. -/
@[expose] def realSymmetricMatrixAssociatedAffineSubspace
    (A : Fin m → ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)))
    (b : EuclideanSpace ℝ (Fin m)) :
    AffineSubspace ℝ (↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))) :=
  (AffineSubspace.mk' b (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin m)))).comap
    (realSymmetricMatrixConstraintMap A).toAffineMap

/-- Membership in the associated affine subspace means satisfying all Frobenius constraints
`⟨Aᵢ, X⟩_F = bᵢ`. -/
theorem mem_realSymmetricMatrixAssociatedAffineSubspace_iff
    {A : Fin m → ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))}
    {b : EuclideanSpace ℝ (Fin m)}
    {X : ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))} :
    X ∈ realSymmetricMatrixAssociatedAffineSubspace A b ↔
      ∀ i : Fin m, ⟪A i, X⟫_F = b i := by
  rw [realSymmetricMatrixAssociatedAffineSubspace, AffineSubspace.mem_comap, AffineSubspace.mem_mk',
    Submodule.mem_bot, vsub_eq_sub, sub_eq_zero]
  constructor
  · intro h i
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) h
  · intro h
    apply PiLp.ext
    intro i
    simpa using h i

end
