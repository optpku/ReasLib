/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gram matrices of regular simplices

For `n ≥ 2`, the regular-simplex Gram matrix has diagonal entries `1` and
off-diagonal entries `-1 / (n - 1)`. It is `n / (n - 1)` times the orthogonal
projection onto the subspace of vectors with coordinate sum zero. Its quadratic
form is the scaled sum of squared deviations from the coordinate mean, and the
matrix is positive semidefinite.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 10.6.
-/

public section

open scoped BigOperators

namespace Matrix

noncomputable section

/-- The regular-simplex Gram matrix on `Fin n` has diagonal entries `1` and constant
off-diagonal entry `-(1 / (n - 1))`. -/
@[expose] def regularSimplexGram (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if i = j then 1 else -((1 : ℝ) / (n - 1))

/-- The entries of the regular-simplex Gram matrix are given by the diagonal test. -/
@[simp] theorem regularSimplexGram_apply (n : ℕ) (i j : Fin n) :
    regularSimplexGram n i j = if i = j then 1 else -((1 : ℝ) / (n - 1)) :=
  rfl

/-- For at least two vertices, the regular-simplex Gram matrix is the centering projector
scaled by `n / (n - 1)`. -/
theorem regularSimplexGram_eq_smul_sub_vecMulVec {n : ℕ} (hn : 2 ≤ n) :
    regularSimplexGram n =
      ((n : ℝ) / (n - 1)) •
        ((1 : Matrix (Fin n) (Fin n) ℝ) -
          ((1 : ℝ) / n) • vecMulVec (fun _ : Fin n ↦ 1) (fun _ : Fin n ↦ 1)) := by
  have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  ext i j
  by_cases hij : i = j
  · subst j
    simp [vecMulVec_apply]
    field_simp [hn0, hn1]
  · simp [vecMulVec_apply, hij]
    field_simp [hn0, hn1]

/-- For at least two vertices, the regular-simplex Gram quadratic form is the centered sum
of squares scaled by `n / (n - 1)`. -/
theorem regularSimplexGram_quadraticForm {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    x ⬝ᵥ (regularSimplexGram n *ᵥ x) =
      ((n : ℝ) / (n - 1)) *
        ((∑ i : Fin n, x i ^ 2) - ((1 : ℝ) / n) * (∑ i : Fin n, x i) ^ 2) := by
  let ones : Fin n → ℝ := fun _ ↦ 1
  have hProj : x ⬝ᵥ (vecMulVec ones ones *ᵥ x) = (∑ i : Fin n, x i) ^ 2 := by
    rw [vecMulVec_mulVec, dotProduct_smul]
    simp [dotProduct, ones, pow_two, mul_comm]
  rw [regularSimplexGram_eq_smul_sub_vecMulVec hn, smul_mulVec, dotProduct_smul,
    sub_mulVec, dotProduct_sub, one_mulVec, smul_mulVec, dotProduct_smul]
  change ((n : ℝ) / (n - 1)) *
    (x ⬝ᵥ x - ((1 : ℝ) / n) * (x ⬝ᵥ (vecMulVec ones ones *ᵥ x))) = _
  rw [hProj]
  simp [dotProduct, pow_two]

/-- For at least two vertices, subtracting a regular-simplex Gram entry from `1` gives zero
on the diagonal and `n / (n - 1)` off the diagonal. -/
theorem one_sub_regularSimplexGram_apply {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    1 - regularSimplexGram n i j = if i = j then 0 else (n : ℝ) / (n - 1) := by
  have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]
    field_simp [hn1]
    ring

/-- The regular-simplex Gram matrix is positive semidefinite when there are at least two
vertices. -/
theorem posSemidef_regularSimplexGram {n : ℕ} (hn : 2 ≤ n) :
    (regularSimplexGram n).PosSemidef := by
  have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hHerm : (regularSimplexGram n).IsHermitian := by
    refine Matrix.IsHermitian.ext ?_
    intro i j
    simp [eq_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hSq : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := x))
  have hScaled : ((1 : ℝ) / n) * (∑ i : Fin n, x i) ^ 2 ≤ ∑ i : Fin n, x i ^ 2 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hn0).mpr (by simpa [mul_comm] using hSq)
  simpa only [star_trivial, regularSimplexGram_quadraticForm hn] using
    mul_nonneg (div_pos hn0 hn1).le (sub_nonneg.mpr hScaled)

end

end Matrix
