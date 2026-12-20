/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.Rank
public import ReasLib.LinearAlgebra.Matrix.RowColumnSum
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The assignment polytope and its affine hull

The assignment polytope consists of nonnegative square arrays with unit
row and column sums. In positive size its affine-hull directions are
exactly the arrays with zero row and column sums, giving affine dimension
`(n - 1)²`. The module also describes the two-by-two case as the segment
between the two permutation arrays and proves feasible perturbation
results for tangent directions.
-/

public section

open scoped BigOperators Matrix

namespace Assignment

/-- The assignment polytope in pair-indexed coordinates consists of the arrays whose associated
square matrices are doubly stochastic. -/
@[expose] def polytope (n : ℕ) : Set (Fin n × Fin n → ℝ) :=
  (fun x ↦ Matrix.of (fun i j ↦ x (i, j))) ⁻¹'
    (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))

/-- A point of `ℝ^{n^2}` belongs to the assignment polytope exactly when each row sum and column
sum is `1` and all coordinates are nonnegative. -/
theorem mem_polytope_iff {n : ℕ} {x : Fin n × Fin n → ℝ} :
    x ∈ polytope n ↔
      (∀ i : Fin n, ∑ j : Fin n, x (i, j) = 1) ∧
        (∀ j : Fin n, ∑ i : Fin n, x (i, j) = 1) ∧
          ∀ i j : Fin n, 0 ≤ x (i, j) := by
  change (Matrix.of (fun i j ↦ x (i, j))) ∈ doublyStochastic ℝ (Fin n) ↔
      (∀ i : Fin n, ∑ j : Fin n, x (i, j) = 1) ∧
        (∀ j : Fin n, ∑ i : Fin n, x (i, j) = 1) ∧
          ∀ i j : Fin n, 0 ≤ x (i, j)
  rw [mem_doublyStochastic_iff_sum]
  constructor
  · rintro ⟨hnonneg, hrow, hcol⟩
    exact ⟨fun i ↦ by simpa [Matrix.of_apply] using hrow i,
      fun j ↦ by simpa [Matrix.of_apply] using hcol j,
      fun i j ↦ by simpa [Matrix.of_apply] using hnonneg i j⟩
  · rintro ⟨hrow, hcol, hnonneg⟩
    exact ⟨fun i j ↦ by simpa [Matrix.of_apply] using hnonneg i j,
      fun i ↦ by simpa [Matrix.of_apply] using hrow i,
      fun j ↦ by simpa [Matrix.of_apply] using hcol j⟩

/-- Every point in the affine hull of the assignment polytope still
satisfies the row-sum and column-sum equations. -/
private theorem affineSpan_polytope_subset_rowColumnSolutionSet {n : ℕ} :
    (affineSpan ℝ (polytope n) : Set (Fin n × Fin n → ℝ)) ⊆
      {x | (∀ i : Fin n, ∑ j : Fin n, x (i, j) = 1) ∧
        (∀ j : Fin n, ∑ i : Fin n, x (i, j) = 1)} := by
  intro x hx
  -- The affine span is closed under affine combinations, and the defining equalities are affine.
  refine affineSpan_induction (k := ℝ) (s := polytope n)
    (p := fun y : Fin n × Fin n → ℝ ↦
      (∀ i : Fin n, ∑ j : Fin n, y (i, j) = 1) ∧
        (∀ j : Fin n, ∑ i : Fin n, y (i, j) = 1)) hx ?_ ?_
  · intro y hy
    rcases mem_polytope_iff.1 hy with ⟨hrow, hcol, -⟩
    exact ⟨hrow, hcol⟩
  · intro c u v w hu hv hw
    rcases hu with ⟨hu_row, hu_col⟩
    rcases hv with ⟨hv_row, hv_col⟩
    rcases hw with ⟨hw_row, hw_col⟩
    constructor
    · intro i
      calc
        ∑ j : Fin n, (c • (u - v) + w) (i, j)
            = ∑ j : Fin n, (c * (u (i, j) - v (i, j)) + w (i, j)) := by
                rfl
        _ = ∑ j : Fin n, c * (u (i, j) - v (i, j)) + ∑ j : Fin n, w (i, j) := by
              rw [Finset.sum_add_distrib]
        _ = c * ∑ j : Fin n, (u (i, j) - v (i, j)) + ∑ j : Fin n, w (i, j) := by
              rw [Finset.mul_sum]
        _ = c * (∑ j : Fin n, u (i, j) - ∑ j : Fin n, v (i, j)) + ∑ j : Fin n, w (i, j) := by
              rw [Finset.sum_sub_distrib]
        _ = c * (1 - 1) + 1 := by rw [hu_row i, hv_row i, hw_row i]
        _ = 1 := by ring
    · intro j
      calc
        ∑ i : Fin n, (c • (u - v) + w) (i, j)
            = ∑ i : Fin n, (c * (u (i, j) - v (i, j)) + w (i, j)) := by
                rfl
        _ = ∑ i : Fin n, c * (u (i, j) - v (i, j)) + ∑ i : Fin n, w (i, j) := by
              rw [Finset.sum_add_distrib]
        _ = c * ∑ i : Fin n, (u (i, j) - v (i, j)) + ∑ i : Fin n, w (i, j) := by
              rw [Finset.mul_sum]
        _ = c * (∑ i : Fin n, u (i, j) - ∑ i : Fin n, v (i, j)) + ∑ i : Fin n, w (i, j) := by
              rw [Finset.sum_sub_distrib]
        _ = c * (1 - 1) + 1 := by rw [hu_col j, hv_col j, hw_col j]
        _ = 1 := by ring

/-- Once a feasible base point is fixed, every direction of the affine
hull lies in the kernel of the assignment-constraint matrix. -/
theorem direction_polytope_le_kernel
    (n : ℕ) (x0 : Fin n × Fin n → ℝ) (hx0 : x0 ∈ polytope n) :
    (affineSpan ℝ (polytope n)).direction ≤
      LinearMap.ker (Matrix.rowColumnSumMatrix n).mulVecLin := by
  have hx0_aff : x0 ∈ affineSpan ℝ (polytope n) :=
    subset_affineSpan ℝ (polytope n) hx0
  have hx0_eq := affineSpan_polytope_subset_rowColumnSolutionSet hx0_aff
  -- Express a direction as a difference from the fixed feasible point `x0`.
  intro v hv
  rw [AffineSubspace.mem_direction_iff_eq_vsub_right hx0_aff] at hv
  rw [LinearMap.mem_ker]
  change Matrix.rowColumnSumMatrix n *ᵥ v = 0
  rw [Matrix.rowColumnSumMatrix_mulVec_zero_iff]
  rcases hv with ⟨x, hx_aff, rfl⟩
  have hx_eq := affineSpan_polytope_subset_rowColumnSolutionSet hx_aff
  constructor
  · intro i
    calc
      ∑ j : Fin n, (x -ᵥ x0) (i, j)
          = ∑ j : Fin n, (x (i, j) - x0 (i, j)) := by
              rfl
      _ = ∑ j : Fin n, x (i, j) - ∑ j : Fin n, x0 (i, j) := by
              rw [Finset.sum_sub_distrib]
      _ = 1 - 1 := by rw [hx_eq.1 i, hx0_eq.1 i]
      _ = 0 := by ring
  · intro j
    calc
      ∑ i : Fin n, (x -ᵥ x0) (i, j)
          = ∑ i : Fin n, (x (i, j) - x0 (i, j)) := by
              rfl
      _ = ∑ i : Fin n, x (i, j) - ∑ i : Fin n, x0 (i, j) := by
              rw [Finset.sum_sub_distrib]
      _ = 1 - 1 := by rw [hx_eq.2 j, hx0_eq.2 j]
      _ = 0 := by ring

/-- For positive size, the uniform point with all entries `1 / (n+1)` is
strictly feasible for the nonnegativity constraints. -/
theorem uniform_mem_polytope_succ (n : ℕ) :
    (fun _ : Fin (n + 1) × Fin (n + 1) ↦ (1 : ℝ) / (n + 1)) ∈ polytope (n + 1) := by
  rw [mem_polytope_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- Every row contains `n + 1` identical entries equal to `1 / (n + 1)`.
    intro i
    have hnn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero n)
    calc
      ∑ j : Fin (n + 1), (fun _ : Fin (n + 1) × Fin (n + 1) ↦ (1 : ℝ) / (n + 1)) (i, j)
          = ∑ _j : Fin (n + 1), ((1 : ℝ) / (n + 1)) := by
              rfl
      _ = (n + 1 : ℝ) * ((1 : ℝ) / (n + 1)) := by
            simp [Finset.sum_const, Fintype.card_fin]
      _ = 1 := by
            field_simp [hnn]
  · -- The same constant computation gives each column sum.
    intro j
    have hnn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero n)
    calc
      ∑ i : Fin (n + 1), (fun _ : Fin (n + 1) × Fin (n + 1) ↦ (1 : ℝ) / (n + 1)) (i, j)
          = ∑ _i : Fin (n + 1), ((1 : ℝ) / (n + 1)) := by
              rfl
      _ = (n + 1 : ℝ) * ((1 : ℝ) / (n + 1)) := by
            simp [Finset.sum_const, Fintype.card_fin]
      _ = 1 := by
            field_simp [hnn]
  · -- Strict positivity is immediate because `n + 1 > 0`.
    intro i j
    have hpos : (0 : ℝ) < n + 1 := by
      exact_mod_cast Nat.succ_pos n
    exact le_of_lt (one_div_pos.mpr hpos)

/-- In the positive-size case, every kernel vector is a direction of the
assignment polytope's affine hull. -/
theorem kernel_le_direction_polytope_succ (n : ℕ) :
    LinearMap.ker (Matrix.rowColumnSumMatrix (n + 1)).mulVecLin ≤
      (affineSpan ℝ (polytope (n + 1))).direction := by
  let x0 : Fin (n + 1) × Fin (n + 1) → ℝ := fun _ ↦ (1 : ℝ) / (n + 1)
  have hx0 : x0 ∈ polytope (n + 1) := by
    simpa [x0] using uniform_mem_polytope_succ n
  rcases mem_polytope_iff.1 hx0 with ⟨hx0_row, hx0_col, -⟩
  have hx0_aff : x0 ∈ affineSpan ℝ (polytope (n + 1)) :=
    subset_affineSpan ℝ (polytope (n + 1)) hx0
  intro v hv
  rw [LinearMap.mem_ker] at hv
  change Matrix.rowColumnSumMatrix (n + 1) *ᵥ v = 0 at hv
  rw [Matrix.rowColumnSumMatrix_mulVec_zero_iff] at hv
  rcases hv with ⟨hv_row, hv_col⟩
  let C : ℝ := ∑ p : Fin (n + 1) × Fin (n + 1), |v p|
  let ε : ℝ := ((1 : ℝ) / (n + 1)) / (C + 1)
  let x : Fin (n + 1) × Fin (n + 1) → ℝ := x0 + ε • v
  have hC_nonneg : 0 ≤ C := by
    exact Finset.sum_nonneg fun p hp ↦ abs_nonneg (v p)
  have hε_pos : 0 < ε := by
    apply div_pos
    · exact one_div_pos.mpr (by exact_mod_cast Nat.succ_pos n)
    · linarith
  have hε_nonneg : 0 ≤ ε := le_of_lt hε_pos
  have hbound : ∀ p : Fin (n + 1) × Fin (n + 1), |v p| ≤ C := by
    intro p
    let rest : ℝ := Finset.sum (Finset.univ.erase p) fun q ↦ |v q|
    have hsplit : C = |v p| + rest := by
      simp [rest, C, Finset.mem_univ]
    have hrest_nonneg : 0 ≤ rest := by
      exact Finset.sum_nonneg fun q hq ↦ abs_nonneg (v q)
    linarith
  have hεC_le : ε * C ≤ (1 : ℝ) / (n + 1) := by
    have hC1_pos : 0 < C + 1 := by
      linarith
    have hfrac :
        C / (C + 1) ≤ (1 : ℝ) := by
      have hdiv :
          C / (C + 1) ≤ (C + 1) / (C + 1) := by
        exact div_le_div_of_nonneg_right (by linarith) hC1_pos.le
      have hone : (C + 1) / (C + 1) = (1 : ℝ) := by
        field_simp [hC1_pos.ne']
      exact hdiv.trans_eq hone
    have hx0_nonneg : 0 ≤ (1 : ℝ) / (n + 1) := by
      exact le_of_lt (one_div_pos.mpr (by exact_mod_cast Nat.succ_pos n))
    have hmul := mul_le_mul_of_nonneg_left hfrac hx0_nonneg
    simpa [ε, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hx : x ∈ polytope (n + 1) := by
    rw [mem_polytope_iff]
    refine ⟨?_, ?_, ?_⟩
    · -- The kernel equations preserve every row sum.
      intro i
      calc
        ∑ j : Fin (n + 1), x (i, j)
            = ∑ j : Fin (n + 1), (x0 (i, j) + ε * v (i, j)) := by
                rfl
        _ = (∑ j : Fin (n + 1), x0 (i, j)) + ∑ j : Fin (n + 1), ε * v (i, j) := by
              rw [Finset.sum_add_distrib]
        _ = (∑ j : Fin (n + 1), x0 (i, j)) + ε * (∑ j : Fin (n + 1), v (i, j)) := by
              rw [Finset.mul_sum]
        _ = 1 + ε * 0 := by rw [hx0_row i, hv_row i]
        _ = 1 := by ring
    · -- The same kernel equations preserve every column sum.
      intro j
      calc
        ∑ i : Fin (n + 1), x (i, j)
            = ∑ i : Fin (n + 1), (x0 (i, j) + ε * v (i, j)) := by
                rfl
        _ = (∑ i : Fin (n + 1), x0 (i, j)) + ∑ i : Fin (n + 1), ε * v (i, j) := by
              rw [Finset.sum_add_distrib]
        _ = (∑ i : Fin (n + 1), x0 (i, j)) + ε * (∑ i : Fin (n + 1), v (i, j)) := by
              rw [Finset.mul_sum]
        _ = 1 + ε * 0 := by rw [hx0_col j, hv_col j]
        _ = 1 := by ring
    · -- The strict positivity of `x0` and the smallness of `ε` keep all coordinates nonnegative.
      intro i j
      have hij_bound : ε * |v (i, j)| ≤ (1 : ℝ) / (n + 1) := by
        exact le_trans (mul_le_mul_of_nonneg_left (hbound (i, j)) hε_nonneg) hεC_le
      have hbase : 0 ≤ (1 : ℝ) / (n + 1) - ε * |v (i, j)| := by
        linarith
      have hcompare :
          (1 : ℝ) / (n + 1) - ε * |v (i, j)| ≤
            (1 : ℝ) / (n + 1) + ε * v (i, j) := by
        have hnegabs : -|v (i, j)| ≤ v (i, j) := neg_abs_le (v (i, j))
        have hmul : ε * (-|v (i, j)|) ≤ ε * v (i, j) := by
          exact mul_le_mul_of_nonneg_left hnegabs hε_nonneg
        simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
          add_le_add_left hmul ((1 : ℝ) / (n + 1))
      have hnonneg :
          0 ≤ (1 : ℝ) / (n + 1) + ε * v (i, j) := by
        exact le_trans hbase hcompare
      simpa [x0, x] using hnonneg
  have hεv_mem :
      ε • v ∈ (affineSpan ℝ (polytope (n + 1))).direction := by
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hx0_aff]
    refine ⟨x, subset_affineSpan ℝ (polytope (n + 1)) hx, ?_⟩
    -- The chosen point is exactly the translate of `x0` by the scaled kernel vector `ε • v`.
    change ε • v = x - x0
    dsimp [x]
    abel
  have hv_mem :
      v ∈ (affineSpan ℝ (polytope (n + 1))).direction := by
    have hscaled :=
      (affineSpan ℝ (polytope (n + 1))).direction.smul_mem ε⁻¹ hεv_mem
    simpa [hε_pos.ne', smul_smul] using hscaled
  exact hv_mem

/-- The affine dimension of the size-`n` assignment polytope is `n * n - (2 * n - 1)`
in natural-number arithmetic. -/
theorem finrank_direction_affineSpan_polytope (n : ℕ) :
    Module.finrank ℝ (affineSpan ℝ (polytope n)).direction =
      n * n - (2 * n - 1) := by
  cases n with
  | zero =>
      -- The ambient space for `n = 0` is zero-dimensional, so the affine-span direction is too.
      apply Nat.eq_zero_of_le_zero
      simpa using
        (Submodule.finrank_le (affineSpan ℝ (polytope 0)).direction :
          Module.finrank ℝ (affineSpan ℝ (polytope 0)).direction ≤
            Module.finrank ℝ (Fin 0 × Fin 0 → ℝ))
  | succ n =>
      have hx0 : (fun _ : Fin (n + 1) × Fin (n + 1) ↦ (1 : ℝ) / (n + 1)) ∈
          polytope (n + 1) := uniform_mem_polytope_succ n
      have hdir_le_ker :
          Module.finrank ℝ (affineSpan ℝ (polytope (n + 1))).direction ≤
            Module.finrank ℝ
              (LinearMap.ker (Matrix.rowColumnSumMatrix (n + 1)).mulVecLin) :=
        Submodule.finrank_mono
          (direction_polytope_le_kernel (n + 1)
            (fun _ ↦ (1 : ℝ) / (n + 1)) hx0)
      have hker_le_dir :
          Module.finrank ℝ
              (LinearMap.ker (Matrix.rowColumnSumMatrix (n + 1)).mulVecLin) ≤
            Module.finrank ℝ (affineSpan ℝ (polytope (n + 1))).direction :=
        Submodule.finrank_mono (kernel_le_direction_polytope_succ n)
      calc
        Module.finrank ℝ (affineSpan ℝ (polytope (n + 1))).direction
            = Module.finrank ℝ
                (LinearMap.ker (Matrix.rowColumnSumMatrix (n + 1)).mulVecLin) := by
                  exact le_antisymm hdir_le_ker hker_le_dir
        _ = Fintype.card (Fin (n + 1) × Fin (n + 1)) -
              (Matrix.rowColumnSumMatrix (n + 1)).rank := by
                simpa using
                  finrank_matrix_kernel_eq_card_sub_rank
                    (Matrix.rowColumnSumMatrix (n + 1))
        _ = (n + 1) * (n + 1) - (2 * (n + 1) - 1) := by
              rw [Matrix.rank_rowColumnSumMatrix]
              simp [Fintype.card_prod, Fintype.card_fin]

/-- Every point of the `2 × 2` assignment polytope is determined by its
`(0,0)`-coordinate. -/
theorem mem_polytope_two_iff {x : (Fin 2 × Fin 2) → ℝ} :
    x ∈ polytope 2 ↔
      ∃ t : ℝ,
        0 ≤ t ∧
          t ≤ 1 ∧
            x (0, 0) = t ∧
              x (0, 1) = 1 - t ∧
                x (1, 0) = 1 - t ∧
                  x (1, 1) = t := by
  rw [mem_polytope_iff]
  constructor
  · rintro ⟨hrow, hcol, hnonneg⟩
    refine ⟨x (0, 0), hnonneg 0 0, ?_, rfl, ?_, ?_, ?_⟩
    · -- The row-sum equation bounds the free parameter above by `1`.
      have hrow0 : x (0, 0) + x (0, 1) = 1 := by
        simpa [Fin.sum_univ_two] using hrow 0
      have hx01_nonneg : 0 ≤ x (0, 1) := hnonneg 0 1
      linarith
    · -- The first row fixes the upper-right entry.
      have hrow0 : x (0, 0) + x (0, 1) = 1 := by
        simpa [Fin.sum_univ_two] using hrow 0
      linarith
    · -- The first column fixes the lower-left entry.
      have hcol0 : x (0, 0) + x (1, 0) = 1 := by
        simpa [Fin.sum_univ_two] using hcol 0
      linarith
    · -- The second row then forces the lower-right entry back to `t`.
      have hrow1 : x (1, 0) + x (1, 1) = 1 := by
        simpa [Fin.sum_univ_two] using hrow 1
      have hcol0 : x (0, 0) + x (1, 0) = 1 := by
        simpa [Fin.sum_univ_two] using hcol 0
      linarith
  · rintro ⟨t, ht_nonneg, ht_le_one, hx00, hx01, hx10, hx11⟩
    refine ⟨?_, ?_, ?_⟩
    · -- The parameterization satisfies both row sums.
      intro i
      fin_cases i <;> simp [hx00, hx01, hx10, hx11]
    · -- The same parameterization satisfies both column sums.
      intro j
      fin_cases j <;> simp [hx00, hx01, hx10, hx11]
    · -- The bounds `0 ≤ t ≤ 1` are exactly the nonnegativity constraints.
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hx00, hx01, hx10, hx11, ht_nonneg, ht_le_one,
        sub_nonneg.mpr ht_le_one]

/-- The diagonal permutation point of `polytope 2`. -/
@[expose] def twoDiag : (Fin 2 × Fin 2) → ℝ :=
  fun p ↦ if p.1 = p.2 then 1 else 0

/-- The off-diagonal permutation point of `polytope 2`. -/
@[expose] def twoSwap : (Fin 2 × Fin 2) → ℝ :=
  fun p ↦ if p.1 = p.2 then 0 else 1

/-- The diagonal permutation point lies in the `2 × 2` assignment
polytope. -/
theorem twoDiag_mem_polytope :
    twoDiag ∈ polytope 2 := by
  -- The diagonal permutation point corresponds to the parameter value `t = 1`.
  refine mem_polytope_two_iff.2 ?_
  refine ⟨1, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [twoDiag]

/-- The off-diagonal permutation point lies in the `2 × 2` assignment
polytope. -/
theorem twoSwap_mem_polytope :
    twoSwap ∈ polytope 2 := by
  -- The off-diagonal permutation point corresponds to the parameter value `t = 0`.
  refine mem_polytope_two_iff.2 ?_
  refine ⟨0, le_rfl, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [twoSwap]

/-- The canonical tangent space for the assignment polytope is its
ambient affine-span direction. -/
@[expose] abbrev tangentSpace (n : ℕ) : Submodule ℝ ((Fin n × Fin n) → ℝ) :=
  (affineSpan ℝ (polytope n)).direction

/-- When `n > 0`, the uniform doubly stochastic point with all entries
`1 / n` belongs to the assignment polytope. -/
theorem uniform_mem_polytope
    {n : ℕ} (hn : 0 < n) :
    (fun _ : Fin n × Fin n ↦ (1 : ℝ) / n) ∈ polytope n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa using uniform_mem_polytope_succ m

/-- For positive size, the tangent space of the assignment polytope is
the kernel of the row-sum and column-sum constraint map. -/
theorem tangentSpace_eq_ker
    {n : ℕ} (hn : 0 < n) :
    tangentSpace n =
      LinearMap.ker (Matrix.rowColumnSumMatrix n).mulVecLin := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine le_antisymm ?_ ?_
  · simpa [tangentSpace] using
      direction_polytope_le_kernel (m + 1)
        (fun _ ↦ (1 : ℝ) / (m + 1))
        (uniform_mem_polytope_succ m)
  · simpa [tangentSpace] using kernel_le_direction_polytope_succ m

/-- Every signed rectangle direction belongs to the tangent space of the
assignment polytope. -/
theorem rectangleDirection_mem_tangentSpace
    {n : ℕ} (hn : 3 ≤ n) (r₁ r₂ c₁ c₂ : Fin n)
    (hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂) :
    Matrix.rectangleDirection n r₁ r₂ c₁ c₂ ∈ tangentSpace n :=
by
  have hn_pos : 0 < n := by omega
  have hkernel :
      Matrix.rectangleDirection n r₁ r₂ c₁ c₂ ∈
        LinearMap.ker (Matrix.rowColumnSumMatrix n).mulVecLin := by
    rw [LinearMap.mem_ker]
    change Matrix.mulVec (Matrix.rowColumnSumMatrix n)
      (Matrix.rectangleDirection n r₁ r₂ c₁ c₂) = 0
    rw [Matrix.rowColumnSumMatrix_mulVec_zero_iff]
    exact ⟨Matrix.sum_columns_rectangleDirection r₁ r₂ c₁ c₂ hr hc,
      Matrix.sum_rows_rectangleDirection r₁ r₂ c₁ c₂ hr hc⟩
  simpa [tangentSpace_eq_ker hn_pos] using hkernel

/-- A feasible point stays in the assignment polytope after a small
perturbation along a zero-row-sum and zero-column-sum direction. -/
theorem add_smul_mem_polytope
    {n : ℕ} {x0 v : (Fin n × Fin n) → ℝ} {ε : ℝ}
    (hx0 : x0 ∈ polytope n) (hε : 0 ≤ ε)
    (hv_row : ∀ r : Fin n, ∑ c : Fin n, v (r, c) = 0)
    (hv_col : ∀ c : Fin n, ∑ r : Fin n, v (r, c) = 0)
    (hcoord : ∀ p : Fin n × Fin n, ε * |v p| ≤ x0 p) :
    x0 + ε • v ∈ polytope n := by
  rw [mem_polytope_iff] at hx0 ⊢
  rcases hx0 with ⟨hx0_row, hx0_col, -⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r
    -- The perturbation preserves row sums because the direction has zero row sums.
    calc
      ∑ c : Fin n, (x0 + ε • v) (r, c)
          = ∑ c : Fin n, x0 (r, c) + ∑ c : Fin n, (ε • v) (r, c) := by
              simp [Finset.sum_add_distrib]
      _ = ∑ c : Fin n, x0 (r, c) + ε * ∑ c : Fin n, v (r, c) := by
            simp [Finset.mul_sum]
      _ = 1 := by
            rw [hx0_row r, hv_row r]
            ring
  · intro c
    -- The same cancellation preserves column sums.
    calc
      ∑ r : Fin n, (x0 + ε • v) (r, c)
          = ∑ r : Fin n, x0 (r, c) + ∑ r : Fin n, (ε • v) (r, c) := by
              simp [Finset.sum_add_distrib]
      _ = ∑ r : Fin n, x0 (r, c) + ε * ∑ r : Fin n, v (r, c) := by
            simp [Finset.mul_sum]
      _ = 1 := by
            rw [hx0_col c, hv_col c]
            ring
  · intro r c
    -- The coordinatewise bound dominates the possible negative part of the perturbation.
    have hcoord_rc := hcoord (r, c)
    have hneg :
        -(ε * |v (r, c)|) ≤ ε * v (r, c) := by
      nlinarith [hε, neg_abs_le (v (r, c))]
    have hsum_nonneg : 0 ≤ x0 (r, c) + ε * v (r, c) := by
      linarith
    simpa using hsum_nonneg

end Assignment
