/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Pullbacks of diagonal forms

For a matrix `B` and diagonal weights `d`, the bilinear form of
`Bᵀ * diagonal d * B` is the weighted dot product of the images under `B`.
Over the reals, this gives a symmetric linear map for any coordinate
equivalence `A` whose quadratic form at `x` is the weighted sum of the
squares of the coordinates of `A x`.
-/

public section

open Matrix
open scoped BigOperators

/-- The bilinear form of the diagonal pullback matrix `Bᵀ * diagonal d * B` is the
weighted sum of the coordinatewise products of `B *ᵥ x` and `B *ᵥ y`. -/
theorem Matrix.dotProduct_mulVec_diagonal_pullback
    {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [CommSemiring R]
    (B : Matrix ι κ R) (d : ι → R) (x y : κ → R) :
    x ⬝ᵥ ((Bᵀ * diagonal d * B) *ᵥ y) = ∑ i, d i * (B *ᵥ x) i * (B *ᵥ y) i := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ac_rfl

/-- For a real coordinate linear equivalence `A` and arbitrary diagonal weights `d`,
there is a dot-product symmetric linear map `Q` whose quadratic form is
`x ↦ ∑ i, d i * (A x i)^2`. -/
theorem LinearEquiv.exists_dotProduct_symmetric_diagonal_pullback
    {n : Nat} (A : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real)) (d : Fin n → Real) :
    ∃ Q : (Fin n → Real) →ₗ[ℝ] (Fin n → Real),
      (∀ x y : Fin n → Real, (Q x) ⬝ᵥ y = x ⬝ᵥ Q y) ∧
        ∀ x : Fin n → Real, (x ⬝ᵥ Q x : Real) = ∑ i : Fin n, d i * (A x i) ^ 2 := by
  let B := LinearMap.toMatrix' A.toLinearMap
  let D := Matrix.diagonal d
  refine ⟨(Bᵀ * D * B).mulVecLin, ?_, ?_⟩
  · intro x y
    simp only [mulVecLin_apply, D]
    rw [dotProduct_comm _ y, dotProduct_mulVec_diagonal_pullback,
      dotProduct_mulVec_diagonal_pullback]
    refine Finset.sum_congr rfl fun i _ => ?_
    ac_rfl
  · intro x
    simp only [mulVecLin_apply, D]
    rw [dotProduct_mulVec_diagonal_pullback]
    simp only [B, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, pow_two, mul_assoc]
