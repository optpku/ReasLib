/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The row and column sum matrix

The assignment constraint matrix sends a square array to its row sums and
column sums. It has rank `2 * n - 1` in natural-number arithmetic, and its
kernel consists of arrays with every row and column sum zero. Signed rectangle
directions give explicit elements of this kernel.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 3.7.
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-- The matrix of the `2n` row-sum and column-sum equations defining the assignment polytope,
with rows indexed by `Fin n ⊕ Fin n` and variables indexed by pairs `(i, j)`. -/
@[expose] def rowColumnSumMatrix (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n × Fin n) ℝ :=
  fun r c ↦
    match r with
    | Sum.inl i => if c.1 = i then 1 else 0
    | Sum.inr j => if c.2 = j then 1 else 0

/-- On a row-equation index `inl i`, the assignment-constraint matrix records whether the first
coordinate of the variable index is `i`. -/
theorem rowColumnSumMatrix_apply_inl (n : ℕ) (i i' j : Fin n) :
    rowColumnSumMatrix n (Sum.inl i) (i', j) = if i' = i then 1 else 0 := by
  rfl

/-- On a column-equation index `inr j`, the assignment-constraint matrix records whether the
second coordinate of the variable index is `j`. -/
theorem rowColumnSumMatrix_apply_inr (n : ℕ) (j i j' : Fin n) :
    rowColumnSumMatrix n (Sum.inr j) (i, j') = if j' = j then 1 else 0 := by
  rfl

/-- For size `n + 1`, the selected columns are the diagonal pairs `(i, i)` and the
superdiagonal pairs `(i, i + 1)`. -/
private def selectedColumn (n : ℕ) : Fin (n + 1) ⊕ Fin n → Fin (n + 1) × Fin (n + 1)
  | Sum.inl i => (i, i)
  | Sum.inr i => (i.castSucc, i.succ)

/-- The first column-sum equation isolates the first diagonal coefficient in a linear
combination of diagonal and superdiagonal columns. -/
private theorem selectedColumns_sum_apply_inr_zero
    (n : ℕ) (g : Fin (n + 1) ⊕ Fin n → ℝ) :
    (∑ s, g s • (rowColumnSumMatrix (n + 1)).col (selectedColumn n s))
      (Sum.inr 0) =
      g (Sum.inl 0) := by
  -- Only the `(0,0)` diagonal column meets the first column equation.
  simp [selectedColumn, Matrix.col, rowColumnSumMatrix_apply_inr, Fintype.sum_sum_type]

/-- At the `i`th row-sum equation, only the diagonal column `(i,i)` and
the superdiagonal column `(i,i+1)` contribute. -/
private theorem selectedColumns_sum_apply_inl_castSucc
    (n : ℕ) (g : Fin (n + 1) ⊕ Fin n → ℝ) (i : Fin n) :
    (∑ s, g s • (rowColumnSumMatrix (n + 1)).col (selectedColumn n s))
      (Sum.inl i.castSucc) =
      g (Sum.inl i.castSucc) + g (Sum.inr i) := by
  -- The row equation indexed by `i` sees exactly the two selected variables in that row.
  simp [selectedColumn, Matrix.col, rowColumnSumMatrix_apply_inl, Fintype.sum_sum_type]

/-- At the `(i+1)`st column-sum equation, only the diagonal column
`(i+1,i+1)` and the superdiagonal column `(i,i+1)` contribute. -/
private theorem selectedColumns_sum_apply_inr_succ
    (n : ℕ) (g : Fin (n + 1) ⊕ Fin n → ℝ) (i : Fin n) :
    (∑ s, g s • (rowColumnSumMatrix (n + 1)).col (selectedColumn n s))
      (Sum.inr i.succ) =
      g (Sum.inl i.succ) + g (Sum.inr i) := by
  -- The matching column equation contains the same superdiagonal coefficient and the next
  -- diagonal coefficient.
  simp [selectedColumn, Matrix.col, rowColumnSumMatrix_apply_inr, Fintype.sum_sum_type]

/-- The diagonal and superdiagonal columns of the row-and-column sum matrix are linearly
independent. -/
private theorem selectedColumns_linearIndependent (n : ℕ) :
    LinearIndependent ℝ
      (fun s : Fin (n + 1) ⊕ Fin n ↦
        (rowColumnSumMatrix (n + 1)).col (selectedColumn n s)) := by
  -- Eliminate the first diagonal coefficient, then
  -- alternate row and column equations to kill the superdiagonal and diagonal terms.
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  have hdiag0 : g (Sum.inl 0) = 0 := by
    have h := congrArg (fun f ↦ f (Sum.inr 0)) hg
    change
      (∑ s, g s • (rowColumnSumMatrix (n + 1)).col (selectedColumn n s))
        (Sum.inr 0) = 0 at h
    rw [selectedColumns_sum_apply_inr_zero] at h
    simpa using h
  have hdiag : ∀ i : Fin (n + 1), g (Sum.inl i) = 0 := by
    refine Fin.induction hdiag0 ?_
    intro i hi
    have hsuper : g (Sum.inr i) = 0 := by
      have h := congrArg (fun f ↦ f (Sum.inl i.castSucc)) hg
      change
        (∑ s, g s • (rowColumnSumMatrix (n + 1)).col (selectedColumn n s))
          (Sum.inl i.castSucc) = 0 at h
      rw [selectedColumns_sum_apply_inl_castSucc] at h
      simpa [hi] using h
    have h := congrArg (fun f ↦ f (Sum.inr i.succ)) hg
    change
      (∑ s, g s • (rowColumnSumMatrix (n + 1)).col (selectedColumn n s))
        (Sum.inr i.succ) = 0 at h
    rw [selectedColumns_sum_apply_inr_succ] at h
    simpa [hsuper] using h
  cases s with
  | inl i =>
      exact hdiag i
  | inr i =>
      have h := congrArg (fun f ↦ f (Sum.inl i.castSucc)) hg
      change
        (∑ s, g s • (rowColumnSumMatrix (n + 1)).col (selectedColumn n s))
          (Sum.inl i.castSucc) = 0 at h
      rw [selectedColumns_sum_apply_inl_castSucc] at h
      simpa [hdiag i.castSucc] using h

/-- For size `n + 1`, the diagonal and superdiagonal columns give the lower rank bound
`2 * (n + 1) - 1`. -/
private theorem rowColumnSumMatrix_rank_lower_bound_succ (n : ℕ) :
    2 * (n + 1) - 1 ≤ (rowColumnSumMatrix (n + 1)).rank := by
  let B : Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin (n + 1)) ℝ :=
    (rowColumnSumMatrix (n + 1))ᵀ.submatrix (selectedColumn n) id
  have hB_rows :
      LinearIndependent ℝ B.row := by
    -- Transposing turns the selected columns into rows of the submatrix `B`.
    exact selectedColumns_linearIndependent n
  have hB_rank : B.rank = Fintype.card (Fin (n + 1) ⊕ Fin n) := by
    exact LinearIndependent.rank_matrix hB_rows
  have hsub :
      B.rank ≤ (rowColumnSumMatrix (n + 1))ᵀ.rank := by
    simpa [B] using
      Matrix.rank_submatrix_le (A := (rowColumnSumMatrix (n + 1))ᵀ)
        (r := selectedColumn n) (c := id)
  have hcard : Fintype.card (Fin (n + 1) ⊕ Fin n) = 2 * (n + 1) - 1 := by
    simp [Fintype.card_sum, Fintype.card_fin]
    omega
  calc
    2 * (n + 1) - 1 = Fintype.card (Fin (n + 1) ⊕ Fin n) := by
      symm
      exact hcard
    _ = B.rank := by
      symm
      exact hB_rank
    _ ≤ (rowColumnSumMatrix (n + 1))ᵀ.rank := hsub
    _ = (rowColumnSumMatrix (n + 1)).rank := by
      exact Matrix.rank_transpose (rowColumnSumMatrix (n + 1))

/-- For size `n + 1`, the signed relation between row and column equations gives the upper
rank bound `2 * (n + 1) - 1`. -/
private theorem rowColumnSumMatrix_rank_upper_bound_succ (n : ℕ) :
    (rowColumnSumMatrix (n + 1)).rank ≤ 2 * (n + 1) - 1 := by
  let relation : (Fin (n + 1) ⊕ Fin (n + 1)) → ℝ :=
    Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
  have hrelation_mem :
      relation ∈ LinearMap.ker ((rowColumnSumMatrix (n + 1))ᵀ).mulVecLin := by
    -- Each variable column meets exactly one row equation and one column equation, so the `+1`
    -- and `-1` contributions cancel.
    rw [LinearMap.mem_ker]
    ext c
    rcases c with ⟨i, j⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    calc
      (∑ x : Fin (n + 1), rowColumnSumMatrix (n + 1) (Sum.inl x) (i, j) * relation (Sum.inl x))
          + ∑ x : Fin (n + 1),
              rowColumnSumMatrix (n + 1) (Sum.inr x) (i, j) * relation (Sum.inr x)
          = (1 : ℝ) + (-1 : ℝ) := by
              rw [Fintype.sum_eq_single i]
              · rw [Fintype.sum_eq_single j]
                · simp [rowColumnSumMatrix, relation]
                · intro x hx
                  have hx' : j ≠ x := by
                    simpa [eq_comm] using hx
                  simp [rowColumnSumMatrix, relation, hx']
              · intro x hx
                have hx' : i ≠ x := by
                  simpa [eq_comm] using hx
                simp [rowColumnSumMatrix, relation, hx']
      _ = 0 := by ring
  have hrelation_ne : relation ≠ 0 := by
    -- The relation is nonzero because it takes value `1` on every row-equation index.
    intro h
    have h0 := congrArg (fun f ↦ f (Sum.inl 0)) h
    simp [relation] at h0
  have hker_ne_bot :
      LinearMap.ker ((rowColumnSumMatrix (n + 1))ᵀ).mulVecLin ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨relation, hrelation_mem, hrelation_ne⟩
  have hker_pos :
      1 ≤ Module.finrank ℝ
        (LinearMap.ker ((rowColumnSumMatrix (n + 1))ᵀ).mulVecLin) := by
    exact (Submodule.one_le_finrank_iff).2 hker_ne_bot
  have hkernel_formula :
      Module.finrank ℝ (LinearMap.ker ((rowColumnSumMatrix (n + 1))ᵀ).mulVecLin) =
        Fintype.card (Fin (n + 1) ⊕ Fin (n + 1)) -
          ((rowColumnSumMatrix (n + 1))ᵀ).rank := by
    simpa using
      finrank_matrix_kernel_eq_card_sub_rank ((rowColumnSumMatrix (n + 1))ᵀ)
  rw [hkernel_formula, Fintype.card_sum, Fintype.card_fin] at hker_pos
  have htranspose_rank :
      ((rowColumnSumMatrix (n + 1))ᵀ).rank ≤ 2 * (n + 1) - 1 := by
    omega
  calc
    (rowColumnSumMatrix (n + 1)).rank
        = ((rowColumnSumMatrix (n + 1))ᵀ).rank := by
            symm
            exact Matrix.rank_transpose (rowColumnSumMatrix (n + 1))
    _ ≤ 2 * (n + 1) - 1 := htranspose_rank

/-- The assignment constraints vanish exactly when all row sums and all
column sums vanish. -/
theorem rowColumnSumMatrix_mulVec_zero_iff {n : ℕ} {v : Fin n × Fin n → ℝ} :
    rowColumnSumMatrix n *ᵥ v = 0 ↔
      (∀ i : Fin n, ∑ j : Fin n, v (i, j) = 0) ∧
        (∀ j : Fin n, ∑ i : Fin n, v (i, j) = 0) := by
  constructor
  · intro h
    constructor
    · intro i
      -- Evaluating the matrix equation at a row-equation index recovers the row sum.
      have hi := congrArg (fun f ↦ f (Sum.inl i)) h
      change ((rowColumnSumMatrix n).row (Sum.inl i)) ⬝ᵥ v = 0 at hi
      simpa [Matrix.row, dotProduct, Fintype.sum_prod_type, rowColumnSumMatrix_apply_inl]
        using hi
    · intro j
      -- Evaluating at a column-equation index recovers the column sum.
      have hj := congrArg (fun f ↦ f (Sum.inr j)) h
      change ((rowColumnSumMatrix n).row (Sum.inr j)) ⬝ᵥ v = 0 at hj
      simpa [Matrix.row, dotProduct, Fintype.sum_prod_type, rowColumnSumMatrix_apply_inr]
        using hj
  · rintro ⟨hrow, hcol⟩
    -- Conversely, the matrix coordinates are exactly the row and column sums.
    ext r
    cases r with
    | inl i =>
        change ((rowColumnSumMatrix n).row (Sum.inl i)) ⬝ᵥ v = 0
        simpa [Matrix.row, dotProduct, Fintype.sum_prod_type, rowColumnSumMatrix_apply_inl]
          using hrow i
    | inr j =>
        change ((rowColumnSumMatrix n).row (Sum.inr j)) ⬝ᵥ v = 0
        simpa [Matrix.row, dotProduct, Fintype.sum_prod_type, rowColumnSumMatrix_apply_inr]
          using hcol j

/-- The real matrix of the row-sum and column-sum equations for size `n` has rank
`2 * n - 1` in natural-number arithmetic. -/
theorem rank_rowColumnSumMatrix (n : ℕ) :
    (rowColumnSumMatrix n).rank = 2 * n - 1 := by
  cases n with
  | zero =>
      -- For `n = 0`, the matrix has no rows and no columns, so its rank is `0`.
      have hA : rowColumnSumMatrix 0 = 0 := by
        ext r c
        exact Fin.elim0 c.1
      simp [hA]
  | succ n =>
      -- For positive size, the upper and lower bounds match the claimed rank.
      exact le_antisymm
        (rowColumnSumMatrix_rank_upper_bound_succ n)
        (rowColumnSumMatrix_rank_lower_bound_succ n)

/-- The signed rectangle array adds one at `(r₁, c₁)` and `(r₂, c₂)` and subtracts one
at `(r₁, c₂)` and `(r₂, c₁)`. Contributions add when indices coincide. -/
@[expose] def rectangleDirection
    (n : ℕ) (r₁ r₂ c₁ c₂ : Fin n) :
    (Fin n × Fin n) → ℝ :=
  Pi.single (r₁, c₁) (1 : ℝ) +
    Pi.single (r₂, c₂) (1 : ℝ) +
    Pi.single (r₁, c₂) (-1 : ℝ) +
    Pi.single (r₂, c₁) (-1 : ℝ)

/-- Summing a coordinate basis function along the columns picks out the
matching row. -/
@[simp] theorem sum_columns_single
    {n : ℕ} (r r₀ c₀ : Fin n) (a : ℝ) :
    ∑ c : Fin n, (Pi.single (r₀, c₀) a : (Fin n × Fin n) → ℝ) (r, c) =
      if r = r₀ then a else 0 := by
  by_cases hr : r = r₀
  · subst hr
    rw [Finset.sum_eq_single_of_mem c₀ (Finset.mem_univ c₀)]
    · simp
    · intro c _ hc
      simp [hc]
  · simp [hr]

/-- Summing a coordinate basis function along the rows picks out the
matching column. -/
@[simp] theorem sum_rows_single
    {n : ℕ} (c c₀ r₀ : Fin n) (a : ℝ) :
    ∑ r : Fin n, (Pi.single (r₀, c₀) a : (Fin n × Fin n) → ℝ) (r, c) =
      if c = c₀ then a else 0 := by
  by_cases hc : c = c₀
  · subst hc
    rw [Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ r₀)]
    · simp
    · intro r _ hr
      simp [hr]
  · simp [hc]

/-- Every row sum of a rectangle direction is zero. -/
theorem sum_columns_rectangleDirection
    {n : ℕ} (r₁ r₂ c₁ c₂ : Fin n) (hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂) :
    ∀ r : Fin n,
      ∑ c : Fin n, rectangleDirection n r₁ r₂ c₁ c₂ (r, c) = 0 :=
by
  intro r
  -- The four `Pi.single` row contributions cancel pairwise on each row.
  by_cases hr₁ : r = r₁
  · subst hr₁
    simp [rectangleDirection, Finset.sum_add_distrib, sum_columns_single, hr]
  · by_cases hr₂ : r = r₂
    · subst hr₂
      simp [rectangleDirection, Finset.sum_add_distrib, sum_columns_single, hr]
    · simp [rectangleDirection, Finset.sum_add_distrib, sum_columns_single,
        hr₁, hr₂]

/-- Every column sum of a rectangle direction is zero. -/
theorem sum_rows_rectangleDirection
    {n : ℕ} (r₁ r₂ c₁ c₂ : Fin n) (hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂) :
    ∀ c : Fin n,
      ∑ r : Fin n, rectangleDirection n r₁ r₂ c₁ c₂ (r, c) = 0 :=
by
  intro c
  -- The symmetric column computation again cancels the four `Pi.single` contributions.
  by_cases hc₁ : c = c₁
  · subst hc₁
    simp [rectangleDirection, Finset.sum_add_distrib, sum_rows_single, hc]
  · by_cases hc₂ : c = c₂
    · subst hc₂
      simp [rectangleDirection, Finset.sum_add_distrib, sum_rows_single, hc]
    · simp [rectangleDirection, Finset.sum_add_distrib, sum_rows_single,
        hc₁, hc₂]

/-- Every coordinate of a rectangle direction lies between `-2` and `2`.
-/
theorem rectangleDirection_bounds
    {n : ℕ} (r₁ r₂ c₁ c₂ : Fin n) (p : Fin n × Fin n) :
    -2 ≤ rectangleDirection n r₁ r₂ c₁ c₂ p ∧
      rectangleDirection n r₁ r₂ c₁ c₂ p ≤ 2 :=
by
  -- Each positive `Pi.single` term lies in `[0, 1]`, and each negative one lies in `[-1, 0]`.
  have h11_nonneg : 0 ≤ (Pi.single (r₁, c₁) (1 : ℝ) : (Fin n × Fin n) → ℝ) p := by
    by_cases hp : p = (r₁, c₁)
    · subst hp
      simp [Pi.single_apply]
    · simp [Pi.single_apply, hp]
  have h11_le : (Pi.single (r₁, c₁) (1 : ℝ) : (Fin n × Fin n) → ℝ) p ≤ 1 := by
    by_cases hp : p = (r₁, c₁)
    · subst hp
      simp [Pi.single_apply]
    · simp [Pi.single_apply, hp]
  have h22_nonneg : 0 ≤ (Pi.single (r₂, c₂) (1 : ℝ) : (Fin n × Fin n) → ℝ) p := by
    by_cases hp : p = (r₂, c₂)
    · subst hp
      simp [Pi.single_apply]
    · simp [Pi.single_apply, hp]
  have h22_le : (Pi.single (r₂, c₂) (1 : ℝ) : (Fin n × Fin n) → ℝ) p ≤ 1 := by
    by_cases hp : p = (r₂, c₂)
    · subst hp
      simp [Pi.single_apply]
    · simp [Pi.single_apply, hp]
  have h12_ge : -1 ≤ (Pi.single (r₁, c₂) (-1 : ℝ) : (Fin n × Fin n) → ℝ) p := by
    by_cases hp : p = (r₁, c₂)
    · subst hp
      simp [Pi.single_apply]
    · simp [Pi.single_apply, hp]
  have h12_nonpos : (Pi.single (r₁, c₂) (-1 : ℝ) : (Fin n × Fin n) → ℝ) p ≤ 0 := by
    by_cases hp : p = (r₁, c₂)
    · subst hp
      simp [Pi.single_apply]
    · simp [Pi.single_apply, hp]
  have h21_ge : -1 ≤ (Pi.single (r₂, c₁) (-1 : ℝ) : (Fin n × Fin n) → ℝ) p := by
    by_cases hp : p = (r₂, c₁)
    · subst hp
      simp [Pi.single_apply]
    · simp [Pi.single_apply, hp]
  have h21_nonpos : (Pi.single (r₂, c₁) (-1 : ℝ) : (Fin n × Fin n) → ℝ) p ≤ 0 := by
    by_cases hp : p = (r₂, c₁)
    · subst hp
      simp [Pi.single_apply]
    · simp [Pi.single_apply, hp]
  constructor
  · -- The lower bound comes from two nonnegative positive terms and two terms bounded below by `-1`.
    change -2 ≤
      (Pi.single (r₁, c₁) (1 : ℝ) : (Fin n × Fin n) → ℝ) p +
        (Pi.single (r₂, c₂) (1 : ℝ) : (Fin n × Fin n) → ℝ) p +
        (Pi.single (r₁, c₂) (-1 : ℝ) : (Fin n × Fin n) → ℝ) p +
        (Pi.single (r₂, c₁) (-1 : ℝ) : (Fin n × Fin n) → ℝ) p
    linarith [h11_nonneg, h22_nonneg, h12_ge, h21_ge]
  · -- The upper bound is symmetric.
    change
      (Pi.single (r₁, c₁) (1 : ℝ) : (Fin n × Fin n) → ℝ) p +
        (Pi.single (r₂, c₂) (1 : ℝ) : (Fin n × Fin n) → ℝ) p +
        (Pi.single (r₁, c₂) (-1 : ℝ) : (Fin n × Fin n) → ℝ) p +
        (Pi.single (r₂, c₁) (-1 : ℝ) : (Fin n × Fin n) → ℝ) p ≤ 2
    linarith [h11_le, h22_le, h12_nonpos, h21_nonpos]

end Matrix
