/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Fin.CenteredWindow
public import ReasLib.LinearAlgebra.Matrix.Periodic
public import ReasLib.LinearAlgebra.Matrix.Toeplitz
import Lean.Elab.Tactic.Omega

/-!
# Circulant embedding of a two-dimensional kernel

A centered kernel table on an odd grid defines a kernel on integer offsets by
extension by zero. The block-circulant generator doubles each base-grid
dimension, places the nonnegative offsets first and the wrapped negative
offsets last, and inserts a zero row and column at the midpoints.

For nonzero doubled periods, evaluating this generator periodically at
differences of base-grid indices gives the same centered table entries as
the original block Toeplitz matrix with Toeplitz blocks.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

open scoped Matrix

universe u

namespace Matrix

variable {α : Type u} [Zero α]

/-- Extend a centered `(2 * n_x - 1) × (2 * n_y - 1)` kernel table to integer offsets.
Read the table at the two centered coordinates when both are present, and return zero otherwise. -/
@[expose] def oddKernel {n_x n_y : ℕ}
    (t : Matrix (Fin (2 * n_x - 1)) (Fin (2 * n_y - 1)) α) :
    ℤ → ℤ → α :=
  fun d_x d_y ↦
    match Fin.centeredWindowIndex n_x d_x, Fin.centeredWindowIndex n_y d_y with
    | some i, some j => t i j
    | _, _ => 0

/-- The integer-indexed kernel reads the centered table when both offset lookups succeed
and is zero if either offset lies outside its window. -/
theorem oddKernel_apply {n_x n_y : ℕ}
    (t : Matrix (Fin (2 * n_x - 1)) (Fin (2 * n_y - 1)) α)
    (d_x d_y : ℤ) :
    Matrix.oddKernel t d_x d_y =
      match Fin.centeredWindowIndex n_x d_x, Fin.centeredWindowIndex n_y d_y with
      | some i, some j => t i j
      | _, _ => 0 := by
  rfl

/-- Assemble the doubled `2 * n_x × 2 * n_y` block-circulant generator from a centered
odd-grid kernel table. Along each axis, nonnegative offsets come first, negative offsets wrap to
the end, and the midpoint gives a zero row or column. -/
@[expose] def blockCirculantExtension {n_x n_y : ℕ}
    (t : Matrix (Fin (2 * n_x - 1)) (Fin (2 * n_y - 1)) α) :
    Matrix (Fin (2 * n_x)) (Fin (2 * n_y)) α :=
  fun i j ↦
    match Fin.circulantEmbeddingIndex n_x i, Fin.circulantEmbeddingIndex n_y j with
    | some i', some j' => t i' j'
    | _, _ => 0

/-- An entry of the doubled generator reads the table at the two embedded coordinates.
If either index is at its axis midpoint, the entry is zero. -/
theorem blockCirculantExtension_apply {n_x n_y : ℕ}
    (t : Matrix (Fin (2 * n_x - 1)) (Fin (2 * n_y - 1)) α)
    (i : Fin (2 * n_x)) (j : Fin (2 * n_y)) :
    Matrix.blockCirculantExtension t i j =
      match Fin.circulantEmbeddingIndex n_x i,
          Fin.circulantEmbeddingIndex n_y j with
      | some i', some j' => t i' j'
      | _, _ => 0 := by
  rfl

/-- The difference of two base-grid indices lies in the centered window at the
row index plus the distance of the column index from the end of the base grid. -/
private theorem centeredWindowIndex_eq_some_of_baseDifference {n : ℕ}
    (i k : Fin n) :
    Fin.centeredWindowIndex n ((((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) : ℤ) =
      some ⟨i.1 + (n - 1 - k.1), by omega⟩ := by
  let d : ℤ := (i : ℕ) - (k : ℕ)
  have hd : 0 ≤ d + (n - 1 : ℤ) ∧ d + (n - 1 : ℤ) < 2 * n - 1 := by
    dsimp [d]
    omega
  change Fin.centeredWindowIndex n d = _
  rw [Fin.centeredWindowIndex, dite_eq_left hd]
  apply congrArg some
  apply Fin.ext
  change Int.toNat (d + (n - 1 : ℤ)) = i.val + (n - 1 - k.val)
  have hcast := Int.toNat_of_nonneg hd.1
  dsimp [d] at hcast
  omega

/-- The BTTB entry at row `(j, i)` and column `(l, k)` of the centered kernel is
the table entry at the centered coordinates of the signed differences `i - k` and `j - l`. -/
theorem bttb_oddKernel_apply {n_x n_y : ℕ}
    (t : Matrix (Fin (2 * n_x - 1)) (Fin (2 * n_y - 1)) α)
    (j l : Fin n_y) (i k : Fin n_x) :
    Matrix.bttb n_x n_y (Matrix.oddKernel t) (j, i) (l, k) =
      t ⟨i.1 + (n_x - 1 - k.1), by omega⟩
        ⟨j.1 + (n_y - 1 - l.1), by omega⟩ := by
  -- Expand the BTTB entry and normalize both odd-kernel indices to the
  -- explicit source-grid offsets.
  rw [Matrix.bttb_apply, Matrix.oddKernel_apply]
  rw [centeredWindowIndex_eq_some_of_baseDifference i k]
  rw [centeredWindowIndex_eq_some_of_baseDifference j l]

/-- Reducing a base-grid difference modulo the doubled period and looking up its
embedded coordinate gives the centered-window position of that difference. -/
private theorem circulantEmbeddingIndex_eq_some_of_periodicBaseDifference
    {n : ℕ} [NeZero (2 * n)] (i k : Fin n) :
    Fin.circulantEmbeddingIndex n
        (Fin.periodicIndexOfNeZero
          ((((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) : ℤ)) =
      some ⟨i.1 + (n - 1 - k.1), by omega⟩ := by
  let d : ℤ := (i : ℕ) - (k : ℕ)
  let p : Fin (2 * n) := Fin.periodicIndexOfNeZero d
  have hval : p.val = Int.toNat (d % (2 * n)) := Fin.periodicIndexOfNeZero_val d
  have hd : -(n - 1 : ℤ) ≤ d ∧ d ≤ n - 1 := by
    dsimp [d]
    omega
  change Fin.circulantEmbeddingIndex n p = _
  by_cases hnonneg : 0 ≤ d
  · -- A nonnegative difference is already in the first half of the doubled grid.
    have hmod : d % (2 * n) = d := Int.emod_eq_of_lt hnonneg (by omega)
    rw [hmod] at hval
    have hcast : (p.val : ℤ) = d := by
      rw [hval, Int.toNat_of_nonneg hnonneg]
    have hlt : p.val < n := by omega
    rw [Fin.circulantEmbeddingIndex, dite_eq_left hlt]
    apply congrArg some
    apply Fin.ext
    change p.val + (n - 1) = i.val + (n - 1 - k.val)
    dsimp [d] at hcast
    omega
  · -- A negative difference wraps once to an index strictly above the midpoint.
    have hwrap : 0 ≤ d + 2 * n := by omega
    have hmod : d % (2 * n) = d + 2 * n := by
      rw [Int.emod_eq_add_self_emod, Int.emod_eq_of_lt hwrap (by omega)]
    rw [hmod] at hval
    have hcast : (p.val : ℤ) = d + 2 * n := by
      rw [hval, Int.toNat_of_nonneg hwrap]
    have hgt : n < p.val := by omega
    rw [Fin.circulantEmbeddingIndex, dite_eq_right (Nat.not_lt_of_ge hgt.le),
      dite_eq_right (Nat.ne_of_gt hgt)]
    apply congrArg some
    apply Fin.ext
    change p.val - (n + 1) = i.val + (n - 1 - k.val)
    dsimp [d] at hcast
    omega

/-- For nonzero doubled periods, the periodic extension of the doubled generator
evaluated at a pair of signed base-grid differences recovers the corresponding centered table
entry. -/
theorem periodicExtension_blockCirculantExtension_apply_baseDifferences
    {n_x n_y : ℕ} [NeZero (2 * n_x)] [NeZero (2 * n_y)]
    (t : Matrix (Fin (2 * n_x - 1)) (Fin (2 * n_y - 1)) α)
    (i k : Fin n_x) (j l : Fin n_y) :
    Matrix.periodicExtensionOfNeZero (Matrix.blockCirculantExtension t)
      (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ))
      (((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)) =
      t ⟨i.1 + (n_x - 1 - k.1), by omega⟩
        ⟨j.1 + (n_y - 1 - l.1), by omega⟩ := by
  -- Reduce the periodized doubled-grid kernel to the wrapped doubled indices.
  rw [Matrix.periodicExtensionOfNeZero_apply, Matrix.blockCirculantExtension_apply]
  -- Then normalize each wrapped doubled-grid index to the explicit source entry.
  rw [circulantEmbeddingIndex_eq_some_of_periodicBaseDifference i k]
  rw [circulantEmbeddingIndex_eq_some_of_periodicBaseDifference j l]

end Matrix
