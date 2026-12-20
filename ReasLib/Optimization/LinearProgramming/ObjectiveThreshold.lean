/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import ReasLib.Optimization.LinearProgramming

/-!
# Objective thresholds as linear constraints

The extra row `-c ⬝ᵥ x ≤ -z` encodes that a feasible point attains
at least the objective level `z`. The module gives the matrix and
right-hand side for a fixed threshold and splits their products with
row multipliers into the original and extra-row contributions.

A second formulation puts the objective level among the variables, so
feasibility of the pair `(z, x)` means that `x` is feasible and its
objective value is at least `z`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 3.3.
-/

open scoped BigOperators Matrix

public section

namespace LinearProgramming

/-- The linear system encoding `c ⬝ᵥ x ≥ z` together with `A *ᵥ x ≤ b`. -/
@[expose] def objective_threshold_matrix
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ) :
    Matrix (Fin (m + 1)) (Fin n) ℝ
  | ⟨0, _⟩, j => -c j
  | ⟨i + 1, hi⟩, j => A ⟨i, Nat.lt_of_succ_lt_succ hi⟩ j

/-- The zeroth row of the threshold matrix is `-c`. -/
@[simp] lemma objective_threshold_matrix_zero
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ)
    (j : Fin n) :
    objective_threshold_matrix A c 0 j = -c j := rfl

/-- Every successor row of the threshold matrix is a row of `A`. -/
@[simp] lemma objective_threshold_matrix_succ
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ)
    (i : Fin m)
    (j : Fin n) :
    objective_threshold_matrix A c i.succ j = A i j := by
  rcases i with ⟨i, hi⟩
  rfl

/-- The right-hand side of the threshold system with level `z`. -/
@[expose] def objective_threshold_rhs
    {m : ℕ}
    (b : Fin m → ℝ)
    (z : ℝ) :
    Fin (m + 1) → ℝ
  | ⟨0, _⟩ => -z
  | ⟨i + 1, hi⟩ => b ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- The zeroth right-hand-side entry of the threshold system is `-z`. -/
@[simp] lemma objective_threshold_rhs_zero
    {m : ℕ}
    (b : Fin m → ℝ)
    (z : ℝ) :
    objective_threshold_rhs b z 0 = -z := rfl

/-- Every successor right-hand-side entry of the threshold system comes
from `b`. -/
@[simp] lemma objective_threshold_rhs_succ
    {m : ℕ}
    (b : Fin m → ℝ)
    (z : ℝ)
    (i : Fin m) :
    objective_threshold_rhs b z i.succ = b i := by
  rcases i with ⟨i, hi⟩
  rfl

/-- The threshold system row multiplier decomposes into the coefficient
on the objective row and the tail multiplier on the original rows. -/
lemma vecMul_objective_threshold_matrix
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ)
    (y : Fin (m + 1) → ℝ) :
    y ᵥ* objective_threshold_matrix A c =
      fun j ↦ -y 0 * c j + ((fun i : Fin m ↦ y i.succ) ᵥ* A) j := by
  ext j
  have hsplit :
      (y ᵥ* objective_threshold_matrix A c) j =
        y 0 * objective_threshold_matrix A c 0 j +
          ∑ i : Fin m, y i.succ * objective_threshold_matrix A c i.succ j := by
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  rw [hsplit]
  simp [Matrix.vecMul, dotProduct]

/-- The threshold-system right-hand side splits into the objective-row
contribution and the original right-hand side. -/
lemma dotProduct_objective_threshold_rhs
    {m : ℕ}
    (b : Fin m → ℝ)
    (z : ℝ)
    (y : Fin (m + 1) → ℝ) :
    y ⬝ᵥ objective_threshold_rhs b z =
      -y 0 * z + (fun i : Fin m ↦ y i.succ) ⬝ᵥ b := by
  have hsplit :
      y ⬝ᵥ objective_threshold_rhs b z =
        y 0 * objective_threshold_rhs b z 0 +
          ∑ i : Fin m, y i.succ * objective_threshold_rhs b z i.succ := by
    rw [dotProduct, Fin.sum_univ_succ]
  rw [hsplit]
  simp [dotProduct]

/-- The augmented matrix with first row `(1, -c)` and remaining rows `(0, A i)`
encodes `z - c ⬝ᵥ x ≤ 0` together with `A *ᵥ x ≤ b`. -/
@[expose] def augmented_objective_matrix
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦ Fin.cases
      (Fin.cases 1 fun j' ↦ -c j')
      (fun i' ↦ Fin.cases 0 fun j' ↦ A i' j')
      i j

/-- The augmented right-hand side has first coordinate `0` and remaining coordinates `b`. -/
@[expose] def augmented_objective_rhs
    {m : ℕ}
    (b : Fin m → ℝ) :
    Fin (m + 1) → ℝ :=
  fun i ↦ Fin.cases 0 b i

/-- Evaluating the augmented matrix at `(z, x)` gives `z - c ⬝ᵥ x` in the first
coordinate and `A *ᵥ x` in the remaining coordinates. -/
lemma augmented_objective_matrix_mulVec_cons
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ)
    (z : ℝ)
    (x : Fin n → ℝ) :
    augmented_objective_matrix A c *ᵥ Fin.cons z x =
      Fin.cons (z - c ⬝ᵥ x) (A *ᵥ x) := by
  -- Evaluate the augmented system row by row.
  ext i
  cases i using Fin.cases with
  | zero =>
      -- The first row is exactly the objective slack `z - c ⬝ᵥ x`.
      simp [augmented_objective_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        sub_eq_add_neg]
  | succ i =>
      -- Every remaining row is one of the original inequalities.
      simp [augmented_objective_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Augmented feasibility at level `z` is exactly primal feasibility of
`x` together with the upper bound `z ≤ c ⬝ᵥ x`. -/
lemma augmented_objective_feasible_iff
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (z : ℝ)
    (x : Fin n → ℝ) :
    augmented_objective_matrix A c *ᵥ Fin.cons z x ≤ augmented_objective_rhs b ↔
      x ∈ primal_feasible_region A b ∧ z ≤ c ⬝ᵥ x := by
  -- Rewrite the augmented system into the first objective row and the original primal rows.
  rw [augmented_objective_matrix_mulVec_cons A c z x, mem_primal_feasible_region_iff A b x]
  constructor
  · intro hAug
    constructor
    · -- The nonzero rows are exactly the original primal inequalities.
      intro i
      simpa [augmented_objective_rhs] using hAug i.succ
    · -- The zero row is the single objective inequality `z - c ⬝ᵥ x ≤ 0`.
      have h0 := hAug 0
      simpa [augmented_objective_rhs] using h0
  · rintro ⟨hx, hz⟩ i
    cases i using Fin.cases with
    | zero =>
        -- Reassemble the first augmented row from the objective upper bound.
        simpa [augmented_objective_rhs] using hz
    | succ i =>
        -- Reassemble the original primal rows into the augmented system.
        simpa [augmented_objective_rhs] using hx i

end LinearProgramming
