/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Rectangular column-stochastic matrices

A rectangular real matrix with nonnegative entries and columns summing
to one maps the standard simplex on its column indices into the standard
simplex on its row indices. On square matrices, this condition agrees
with Mathlib's column-stochastic predicate.

Dividing each column by its sum gives a matrix that preserves the sum
of the coordinates of any vector, provided the column sums are nonzero.
For a nonnegative matrix with positive column sums, this normalization
produces a column-stochastic matrix.
-/

public section

open scoped BigOperators

universe u v

namespace Matrix

/-- A rectangular real matrix is column stochastic when its entries are nonnegative and each
column sums to `1`. -/
@[expose] def IsColStochasticRect {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) : Prop :=
  (∀ i j, 0 ≤ K i j) ∧ ∀ j, ∑ i, K i j = 1

/-- A rectangular real matrix is column stochastic if and only if its entries are nonnegative
and each column sums to `1`. -/
theorem isColStochasticRect_iff {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) :
    K.IsColStochasticRect ↔ (∀ i j, 0 ≤ K i j) ∧ ∀ j, ∑ i, K i j = 1 :=
  Iff.rfl

/-- Every entry of a rectangular column-stochastic matrix is nonnegative. -/
theorem IsColStochasticRect.nonneg {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    {K : Matrix ι κ ℝ} (hK : K.IsColStochasticRect) (i : ι) (j : κ) : 0 ≤ K i j :=
  hK.1 i j

/-- Every column of a rectangular column-stochastic matrix sums to `1`. -/
theorem IsColStochasticRect.sum_col_eq_one {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    {K : Matrix ι κ ℝ} (hK : K.IsColStochasticRect) (j : κ) : ∑ i, K i j = 1 :=
  hK.2 j

/-- In the square case, `Matrix.IsColStochasticRect` is exactly mathlib's canonical
`Matrix.colStochastic` predicate. -/
theorem isColStochasticRect_iff_mem_colStochastic {n : Type u} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) :
    K.IsColStochasticRect ↔ K ∈ Matrix.colStochastic ℝ n := by
  rw [isColStochasticRect_iff, Matrix.mem_colStochastic_iff_sum]

/-- A square rectangular column-stochastic matrix is column stochastic in mathlib's canonical
sense. -/
theorem IsColStochasticRect.mem_colStochastic {n : Type u} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} (hK : K.IsColStochasticRect) :
    K ∈ Matrix.colStochastic ℝ n :=
  (isColStochasticRect_iff_mem_colStochastic K).mp hK

/-- Applying a rectangular column-stochastic matrix to a point of `stdSimplex ℝ κ` produces a
point of `stdSimplex ℝ ι`. -/
theorem IsColStochasticRect.mulVec_mem_stdSimplex
    {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    {K : Matrix ι κ ℝ} {f : κ → ℝ} (hK : K.IsColStochasticRect) (hf : f ∈ standardSimplex ℝ κ) :
    K *ᵥ f ∈ standardSimplex ℝ ι := by
  refine ⟨?_, ?_⟩
  · intro i
    -- Each entry of `K *ᵥ f` is a finite sum of nonnegative terms.
    suffices hsum : 0 ≤ ∑ j, K i j * f j by
      simpa only [Matrix.mulVec, dotProduct] using hsum
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK.nonneg i j) (hf.1 j)
  · -- Column normalization preserves the total mass of a simplex point.
    simp_rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ i, K i j * f j = ∑ j, (∑ i, K i j) * f j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [← Finset.sum_mul]
      _ = ∑ j, f j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [hK.sum_col_eq_one j, one_mul]
      _ = 1 := hf.2

/-- The matrix obtained by normalizing each column of `K` by its column sum. -/
noncomputable def columnNormalized {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  fun i j ↦ K i j / ∑ i', K i' j

/-- The entrywise normalization formula for `Matrix.columnNormalized`. -/
theorem columnNormalized_apply {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (i : ι) (j : κ) :
    columnNormalized K i j = K i j / ∑ i', K i' j := by
  rfl

/-- If every column sum of `K` is nonzero, then every column of `Matrix.columnNormalized K`
sums to `1`. -/
theorem columnNormalized_sum_col_eq_one {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hcol : ∀ j, ∑ i, K i j ≠ 0) (j : κ) :
    ∑ i, columnNormalized K i j = 1 := by
  -- Pull the common denominator out of the column sum and cancel it.
  simp_rw [columnNormalized_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  simpa [div_eq_mul_inv] using
    (div_self (hcol j) : (∑ i, K i j) / (∑ i, K i j) = (1 : ℝ))

/-- A rectangular real matrix whose columns each sum to `1` preserves total mass under
`Matrix.mulVec`. -/
theorem sum_mulVec_eq_sum_of_sum_col_eq_one {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (S : Matrix ι κ ℝ) (f : κ → ℝ) (hS : ∀ j, ∑ i, S i j = 1) :
    ∑ i, (S *ᵥ f) i = ∑ j, f j := by
  -- Swap the finite sums so each column-sum hypothesis can be applied directly.
  simp_rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, hS j, one_mul]

/-- If every column sum of `K` is nonzero, then `Matrix.columnNormalized K` preserves the total
mass of every real vector under `Matrix.mulVec`. -/
theorem columnNormalized_sum_mulVec_eq_sum {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hcol : ∀ j, ∑ i, K i j ≠ 0) (f : κ → ℝ) :
    ∑ i, (columnNormalized K *ᵥ f) i = ∑ j, f j := by
  exact sum_mulVec_eq_sum_of_sum_col_eq_one (S := columnNormalized K) (f := f)
    (fun j ↦ columnNormalized_sum_col_eq_one K hcol j)

/-- Nonnegative entries and positive column sums make `Matrix.columnNormalized K` a rectangular
column-stochastic matrix. -/
theorem columnNormalized_isColStochasticRect {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j)
    (hcol_pos : ∀ j, 0 < ∑ i, K i j) :
    (columnNormalized K).IsColStochasticRect := by
  rw [isColStochasticRect_iff]
  constructor
  · intro i j
    rw [columnNormalized_apply]
    exact div_nonneg (hK_nonneg i j) (le_of_lt (hcol_pos j))
  · intro j
    exact columnNormalized_sum_col_eq_one K (fun j ↦ ne_of_gt (hcol_pos j)) j

end Matrix
