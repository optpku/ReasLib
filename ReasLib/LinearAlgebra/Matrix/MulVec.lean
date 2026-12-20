/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
The two diagonal-weighted identities are released under the following license.
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Basic.Real.Basic

/-!
# Matrix-vector multiplication and diagonal weights

For a rectangular real matrix, `Matrix.mulVec_eq_sum_smul_cols` expresses its product
with a vector as the sum of its columns weighted by the corresponding vector coordinates.
Right multiplication by a diagonal matrix adds a weight to each column in this expansion
and yields a weighted coordinate sum when pairing two vectors.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

open scoped BigOperators Matrix

public section

namespace Matrix

variable {m n : ℕ}

/-- A real matrix-vector product is the sum of the matrix columns scaled by the
corresponding vector coordinates. -/
theorem mulVec_eq_sum_smul_cols
    (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    A *ᵥ x = ∑ j : Fin n, x j • A.col j := by
  -- Compare both sides coordinatewise and unfold the standard matrix multiplication formula.
  ext i
  simp [Matrix.mulVec_eq_sum, Matrix.col_apply, mul_comm]

/-- Applying a rectangular real matrix with its columns scaled by `d` to `x`
sums the columns scaled by the corresponding weights and vector coordinates. -/
lemma mul_diagonal_mulVec {m n : Type*} [DecidableEq n] [Fintype n]
    (d : n → ℝ) (x : n → ℝ) (A : Matrix m n ℝ) :
    (A * Matrix.diagonal d) *ᵥ x = ∑ i, d i • x i • A.col i := by
  ext j
  simp [mulVec_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, col_apply,
    smul_eq_mul, mul_left_comm, mul_comm]

/-- The dot product of `x` multiplied on the right by the real diagonal matrix
with entries `d` and the vector `y` is the sum of the coordinate products weighted by `d`. -/
lemma vecMul_diagonal_dotProduct {m : Type*} [Fintype m] [DecidableEq m]
    (d x y : m → ℝ) :
    x ᵥ* Matrix.diagonal d ⬝ᵥ y = ∑ i, d i * x i * y i := by
  simp [dotProduct, vecMul_diagonal, mul_comm (x _) (d _)]

/-- The matrix of pairings between two families computes the bilinear form
on linear combinations. Neither family needs to be independent. -/
theorem dotProduct_mulVec_of_bilinear
    {𝕜 ι κ X Y : Type*} [CommSemiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X]
    [AddCommMonoid Y] [Module 𝕜 Y] [Fintype ι] [Fintype κ]
    (B : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (x : ι → X) (y : κ → Y) (c : ι → 𝕜) (d : κ → 𝕜) :
    c ⬝ᵥ (Matrix.of fun i j => B (x i) (y j)) *ᵥ d =
      B (∑ i, c i • x i) (∑ j, d j • y j) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

/-- Recombine the two families of a bilinear pairing independently. Neither
family needs to be a basis and the coefficient matrices can be rectangular. -/
theorem of_bilinear_sum_smul {𝕜 ι κ α β X Y : Type*} [CommSemiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [AddCommMonoid Y] [Module 𝕜 Y]
    [Fintype ι] [Fintype κ]
    (B : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (x : ι → X) (y : κ → Y)
    (C : Matrix ι α 𝕜) (D : Matrix κ β 𝕜) :
    (Matrix.of fun i j => B (∑ k, C k i • x k) (∑ l, D l j • y l)) =
      C.transpose * (Matrix.of fun k l => B (x k) (y l)) * D := by
  rw [Matrix.mul_assoc]
  ext i j
  exact (dotProduct_mulVec_of_bilinear B x y (C · i) (D · j)).symm

end Matrix
