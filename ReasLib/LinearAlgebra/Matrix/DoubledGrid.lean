/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Zero padding on a doubled grid

For a complex matrix indexed by a rectangular grid, this module defines an
embedding into a grid with twice as many rows and columns. The original entries
occupy the upper-left block and every other entry is zero. A companion operation
extracts the upper-left block of the original dimensions from a doubled-grid
matrix.
-/

public section

noncomputable section

namespace Matrix

/-- Zero-pad an `n_x × n_y` array into the upper-left block of the doubled
`(n_x + n_x) × (n_y + n_y)` grid, with zeros elsewhere. -/
@[expose] def blockCirculantExtensionZeroPad
    {n_x n_y : ℕ}
    (r : Matrix (Fin n_x) (Fin n_y) ℂ) :
    Matrix (Fin (2 * n_x)) (Fin (2 * n_y)) ℂ :=
  Matrix.of fun i j ↦
    if hix : i.1 < n_x then
      if hjy : j.1 < n_y then
        r ⟨i.1, hix⟩ ⟨j.1, hjy⟩
      else
        0
    else
      0

/-- A zero-padded entry agrees with the original entry when the row coordinate is
below `n_x` and the column coordinate is below `n_y`. It is zero otherwise. -/
theorem blockCirculantExtensionZeroPad_apply
    {n_x n_y : ℕ}
    (r : Matrix (Fin n_x) (Fin n_y) ℂ)
    (i : Fin (2 * n_x)) (j : Fin (2 * n_y)) :
    Matrix.blockCirculantExtensionZeroPad r i j =
      if hix : i.1 < n_x then
        if hjy : j.1 < n_y then
          r ⟨i.1, hix⟩ ⟨j.1, hjy⟩
        else
          0
      else
        0 := by
  simp [Matrix.blockCirculantExtensionZeroPad]

/-- Extract the leading `n_x × n_y` block from a doubled-grid array. -/
abbrev blockCirculantExtensionLeadingBlock
    {n_x n_y : ℕ}
    (sExt : Matrix (Fin (2 * n_x)) (Fin (2 * n_y)) ℂ) :
    Matrix (Fin n_x) (Fin n_y) ℂ :=
  Matrix.subUpLeft
    (Matrix.reindex (finCongr (two_mul n_x)) (finCongr (two_mul n_y)) sExt)

end Matrix
