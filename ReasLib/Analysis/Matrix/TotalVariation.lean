/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt

/-!
# Discrete total variation of real matrices

The isotropic total variation sums the Euclidean norms of the horizontal
and vertical forward differences at each matrix entry. The anisotropic
total variation sums the absolute values of those differences. Differences
past the right or bottom boundary are zero. The resulting formulas
identify the interior, last-row, and last-column contributions, and both
variations vanish if either dimension is zero.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

section

open Matrix

variable {rows cols : ℕ}

/-- The next-column entry of a real matrix, with the current entry used at the right boundary. -/
def rightBoundaryExtension
    (x : Matrix (Fin rows) (Fin cols) ℝ) (i : Fin rows) (j : Fin cols) : ℝ :=
  if h : j.1 + 1 < cols then x i ⟨j.1 + 1, h⟩ else x i j

/-- The next-row entry of a real matrix, with the current entry used at the bottom boundary. -/
def downBoundaryExtension
    (x : Matrix (Fin rows) (Fin cols) ℝ) (i : Fin rows) (j : Fin cols) : ℝ :=
  if h : i.1 + 1 < rows then x ⟨i.1 + 1, h⟩ j else x i j

/-- At an interior column, the right boundary extension evaluates the next column. -/
@[simp] theorem rightBoundaryExtension_castSucc
    (x : Matrix (Fin rows) (Fin (cols + 1)) ℝ) (i : Fin rows) (j : Fin cols) :
    rightBoundaryExtension x i (Fin.castSucc j) = x i j.succ := by
  -- The interior branch of the boundary extension is active on every `castSucc` column.
  dsimp [rightBoundaryExtension]
  split_ifs with h
  · congr 1
  · exfalso
    exact h j.succ.is_lt

/-- At the last column, the right boundary extension fixes the current entry. -/
@[simp] theorem rightBoundaryExtension_last
    (x : Matrix (Fin rows) (Fin (cols + 1)) ℝ) (i : Fin rows) :
    rightBoundaryExtension x i (Fin.last cols) = x i (Fin.last cols) := by
  -- The last column falls into the boundary branch, so no forward step is taken.
  simp [rightBoundaryExtension]

/-- At an interior row, the downward boundary extension evaluates the next row. -/
@[simp] theorem downBoundaryExtension_castSucc
    (x : Matrix (Fin (rows + 1)) (Fin cols) ℝ) (i : Fin rows) (j : Fin cols) :
    downBoundaryExtension x (Fin.castSucc i) j = x i.succ j := by
  -- The interior branch of the boundary extension is active on every `castSucc` row.
  dsimp [downBoundaryExtension]
  split_ifs with h
  · congr 1
  · exfalso
    exact h i.succ.is_lt

/-- At the last row, the downward boundary extension fixes the current entry. -/
@[simp] theorem downBoundaryExtension_last
    (x : Matrix (Fin (rows + 1)) (Fin cols) ℝ) (j : Fin cols) :
    downBoundaryExtension x (Fin.last rows) j = x (Fin.last rows) j := by
  -- The last row falls into the boundary branch, so no downward step is taken.
  simp [downBoundaryExtension]

/-- The Euclidean norm of the horizontal and vertical forward differences at a matrix entry,
with a zero difference at the right and bottom boundaries. -/
def isotropic_two_dimensional_total_variation_site_term
    (x : Matrix (Fin rows) (Fin cols) ℝ) (ij : Fin rows × Fin cols) : ℝ :=
  let i := ij.1
  let j := ij.2
  let xij := x i j
  let right := rightBoundaryExtension x i j
  let down := downBoundaryExtension x i j
  Real.sqrt ((xij - right) ^ (2 : ℕ) + (xij - down) ^ (2 : ℕ))

/-- The sum of the absolute horizontal and vertical forward differences at a matrix entry,
with a zero difference at the right and bottom boundaries. -/
def anisotropic_two_dimensional_total_variation_site_term
    (x : Matrix (Fin rows) (Fin cols) ℝ) (ij : Fin rows × Fin cols) : ℝ :=
  let i := ij.1
  let j := ij.2
  let xij := x i j
  let right := rightBoundaryExtension x i j
  let down := downBoundaryExtension x i j
  |xij - right| + |xij - down|

/-- At an interior matrix entry, the isotropic site term is the square root of the sum
of squared horizontal and vertical forward differences. -/
@[simp] theorem isotropic_site_term_castSucc_castSucc
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows) (j : Fin cols) :
    isotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.castSucc j) =
      Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^ (2 : ℕ) +
        (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ)) := by
  -- Both boundary extensions move to the adjacent interior entries.
  simp [isotropic_two_dimensional_total_variation_site_term]

/-- On the last row, the isotropic site term is the absolute horizontal forward difference. -/
@[simp] theorem isotropic_site_term_last_row
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (j : Fin cols) :
    isotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.castSucc j) =
      |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| := by
  -- The vertical difference vanishes on the last row, leaving a one-dimensional boundary term.
  calc
    isotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.castSucc j) =
        Real.sqrt ((x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ) ^ (2 : ℕ)) := by
      simp [isotropic_two_dimensional_total_variation_site_term]
    _ = |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| := by
      simpa using
        Real.sqrt_sq_eq_abs (x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ)

/-- On the last column, the isotropic site term is the absolute vertical forward difference. -/
@[simp] theorem isotropic_site_term_last_col
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows) :
    isotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.last cols) =
      |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  -- The horizontal difference vanishes on the last column, leaving a one-dimensional boundary
  -- term.
  calc
    isotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.last cols) =
        Real.sqrt ((x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)) ^ (2 : ℕ)) := by
      simp [isotropic_two_dimensional_total_variation_site_term]
    _ = |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
      simpa using
        Real.sqrt_sq_eq_abs (x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols))

/-- The isotropic site term at the bottom-right corner is zero. -/
@[simp] theorem isotropic_site_term_last_last
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    isotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.last cols) = 0 := by
  -- Both boundary extensions fix the corner entry, so both forward differences vanish.
  simp [isotropic_two_dimensional_total_variation_site_term]

/-- At an interior matrix entry, the anisotropic site term is the sum of the absolute
horizontal and vertical forward differences. -/
@[simp] theorem anisotropic_site_term_castSucc_castSucc
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows) (j : Fin cols) :
    anisotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.castSucc j) =
      (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
        |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|) := by
  -- Both boundary extensions move to the adjacent interior entries.
  simp [anisotropic_two_dimensional_total_variation_site_term]

/-- On the last row, the anisotropic site term is the absolute horizontal forward difference. -/
@[simp] theorem anisotropic_site_term_last_row
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (j : Fin cols) :
    anisotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.castSucc j) =
      |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| := by
  -- The downward boundary extension fixes the last-row entry, so the vertical part is zero.
  simp [anisotropic_two_dimensional_total_variation_site_term]

/-- On the last column, the anisotropic site term is the absolute vertical forward difference. -/
@[simp] theorem anisotropic_site_term_last_col
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows) :
    anisotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.last cols) =
      |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  -- The rightward boundary extension fixes the last-column entry, so the horizontal part is zero.
  simp [anisotropic_two_dimensional_total_variation_site_term]

/-- The anisotropic site term at the bottom-right corner is zero. -/
@[simp] theorem anisotropic_site_term_last_last
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    anisotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.last cols) = 0 := by
  -- Both forward differences vanish at the corner.
  simp [anisotropic_two_dimensional_total_variation_site_term]

/-- The isotropic total variation of a real matrix is the sum of its site contributions. -/
def isotropic_two_dimensional_total_variation (x : Matrix (Fin rows) (Fin cols) ℝ) : ℝ :=
  ∑ ij : Fin rows × Fin cols, isotropic_two_dimensional_total_variation_site_term x ij

/-- The isotropic total variation evaluates to the finite sum of its site contributions. -/
@[simp] theorem isotropic_two_dimensional_total_variation_apply
    (x : Matrix (Fin rows) (Fin cols) ℝ) :
    isotropic_two_dimensional_total_variation x =
      ∑ ij : Fin rows × Fin cols, isotropic_two_dimensional_total_variation_site_term x ij := rfl

/-- The isotropic total variation of a matrix with no rows is zero. -/
@[simp] theorem isotropic_two_dimensional_total_variation_zero_rows
    (x : Matrix (Fin 0) (Fin cols) ℝ) :
    isotropic_two_dimensional_total_variation x = 0 := by
  -- With no rows, the site index set is empty.
  simp [isotropic_two_dimensional_total_variation]

/-- The isotropic total variation of a matrix with no columns is zero. -/
@[simp] theorem isotropic_two_dimensional_total_variation_zero_cols
    (x : Matrix (Fin rows) (Fin 0) ℝ) :
    isotropic_two_dimensional_total_variation x = 0 := by
  -- With no columns, the site index set is empty.
  simp [isotropic_two_dimensional_total_variation]

/-- For a matrix with successor-sized dimensions, the sum of isotropic site contributions
is the sum of the interior, last-row, and last-column contributions. -/
private theorem isotropic_two_dimensional_total_variation_site_sum_nonempty_expansion
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    (∑ ij : Fin (rows + 1) × Fin (cols + 1),
        isotropic_two_dimensional_total_variation_site_term x ij) =
      ∑ i : Fin rows, ∑ j : Fin cols,
        Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^ (2 : ℕ) +
          (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ)) +
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
      ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  have h_interior_rows :
      ∑ i : Fin rows, ∑ j : Fin (cols + 1),
        isotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, j) =
      (∑ i : Fin rows, ∑ j : Fin cols,
        Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^
            (2 : ℕ) +
          (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ))) +
        ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
    -- Split each interior row into its interior columns and its last-column boundary site.
    calc
      ∑ i : Fin rows, ∑ j : Fin (cols + 1),
          isotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, j) =
        ∑ i : Fin rows,
          ((∑ j : Fin cols,
              Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^
                  (2 : ℕ) +
                (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^
                  (2 : ℕ))) +
            |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)|) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Fin.sum_univ_castSucc]
          simp
      _ =
          (∑ i : Fin rows, ∑ j : Fin cols,
            Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^
                (2 : ℕ) +
              (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ))) +
            ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
          rw [Finset.sum_add_distrib]
  have h_last_row :
      ∑ j : Fin (cols + 1),
        isotropic_two_dimensional_total_variation_site_term x (Fin.last rows, j) =
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| := by
    -- Split the last row into its interior columns and the vanishing bottom-right corner.
    rw [Fin.sum_univ_castSucc]
    simp
  -- Split the product index set into interior rows and the last row, then split columns inside
  -- the interior rows.
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  calc
    (∑ i : Fin rows, ∑ j : Fin (cols + 1),
        isotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, j)) +
      ∑ j : Fin (cols + 1),
        isotropic_two_dimensional_total_variation_site_term x (Fin.last rows, j) =
      ((∑ i : Fin rows, ∑ j : Fin cols,
          Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^
              (2 : ℕ) +
            (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ))) +
          ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)|) +
        ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| := by
          rw [h_interior_rows, h_last_row]
    _ =
        ∑ i : Fin rows, ∑ j : Fin cols,
          Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^ (2 : ℕ) +
            (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ)) +
        ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
        ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
          simp [add_left_comm, add_comm]

/-- For a matrix with successor-sized dimensions, the isotropic total variation is the sum
of the interior, last-row, and last-column contributions. -/
theorem isotropic_two_dimensional_total_variation_formula
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    isotropic_two_dimensional_total_variation x =
      ∑ i : Fin rows, ∑ j : Fin cols,
        Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^ (2 : ℕ) +
          (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ)) +
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
      ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  -- The public formula is exactly the nonempty expansion of the isotropic site sum.
  simpa [isotropic_two_dimensional_total_variation] using
    isotropic_two_dimensional_total_variation_site_sum_nonempty_expansion x

/-- The anisotropic total variation of a real matrix is the sum of its site contributions. -/
def anisotropic_two_dimensional_total_variation (x : Matrix (Fin rows) (Fin cols) ℝ) : ℝ :=
  ∑ ij : Fin rows × Fin cols, anisotropic_two_dimensional_total_variation_site_term x ij

/-- The anisotropic total variation evaluates to the finite sum of its site contributions. -/
@[simp] theorem anisotropic_two_dimensional_total_variation_apply
    (x : Matrix (Fin rows) (Fin cols) ℝ) :
    anisotropic_two_dimensional_total_variation x =
      ∑ ij : Fin rows × Fin cols, anisotropic_two_dimensional_total_variation_site_term x ij := rfl

/-- The anisotropic total variation of a matrix with no rows is zero. -/
@[simp] theorem anisotropic_two_dimensional_total_variation_zero_rows
    (x : Matrix (Fin 0) (Fin cols) ℝ) :
    anisotropic_two_dimensional_total_variation x = 0 := by
  -- With no rows, the site index set is empty.
  simp [anisotropic_two_dimensional_total_variation]

/-- The anisotropic total variation of a matrix with no columns is zero. -/
@[simp] theorem anisotropic_two_dimensional_total_variation_zero_cols
    (x : Matrix (Fin rows) (Fin 0) ℝ) :
    anisotropic_two_dimensional_total_variation x = 0 := by
  -- With no columns, the site index set is empty.
  simp [anisotropic_two_dimensional_total_variation]

/-- For a matrix with successor-sized dimensions, the sum of anisotropic site contributions
is the sum of the interior, last-row, and last-column contributions. -/
private theorem anisotropic_two_dimensional_total_variation_site_sum_nonempty_expansion
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    (∑ ij : Fin (rows + 1) × Fin (cols + 1),
        anisotropic_two_dimensional_total_variation_site_term x ij) =
      ∑ i : Fin rows, ∑ j : Fin cols,
        (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
          |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|) +
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
      ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  have h_interior_rows :
      ∑ i : Fin rows, ∑ j : Fin (cols + 1),
        anisotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, j) =
      (∑ i : Fin rows, ∑ j : Fin cols,
        (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
          |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|)) +
        ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
    -- Split each interior row into its interior columns and its last-column boundary site.
    calc
      ∑ i : Fin rows, ∑ j : Fin (cols + 1),
          anisotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, j) =
        ∑ i : Fin rows,
          ((∑ j : Fin cols,
              (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
                |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|)) +
            |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)|) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Fin.sum_univ_castSucc]
          simp
      _ =
          (∑ i : Fin rows, ∑ j : Fin cols,
            (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
              |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|)) +
            ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
          rw [Finset.sum_add_distrib]
  have h_last_row :
      ∑ j : Fin (cols + 1),
        anisotropic_two_dimensional_total_variation_site_term x (Fin.last rows, j) =
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| := by
    -- Split the last row into its interior columns and the vanishing bottom-right corner.
    rw [Fin.sum_univ_castSucc]
    simp
  -- Split the product index set into interior rows and the last row, then split columns inside
  -- the interior rows.
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  calc
    (∑ i : Fin rows, ∑ j : Fin (cols + 1),
        anisotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, j)) +
      ∑ j : Fin (cols + 1),
        anisotropic_two_dimensional_total_variation_site_term x (Fin.last rows, j) =
      ((∑ i : Fin rows, ∑ j : Fin cols,
          (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
            |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|)) +
          ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)|) +
        ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| := by
          rw [h_interior_rows, h_last_row]
    _ =
        ∑ i : Fin rows, ∑ j : Fin cols,
          (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
            |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|) +
        ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
        ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
          simp [add_assoc, add_comm]

/-- For a matrix with successor-sized dimensions, the anisotropic total variation is the sum
of the interior, last-row, and last-column contributions. -/
theorem anisotropic_two_dimensional_total_variation_formula
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    anisotropic_two_dimensional_total_variation x =
      ∑ i : Fin rows, ∑ j : Fin cols,
        (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
          |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|) +
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
      ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  -- The public formula is exactly the nonempty expansion of the anisotropic site sum.
  simpa [anisotropic_two_dimensional_total_variation] using
    anisotropic_two_dimensional_total_variation_site_sum_nonempty_expansion x

end
