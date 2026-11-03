/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
import ReasLib.LinearAlgebra.Matrix.DiagonalDominance
import StacksCheckRecall

@[expose] public section

open scoped BigOperators

/- Lemma 55.2.1 (2): if a complex square matrix is strictly row diagonally dominant
after weighting its columns by positive real numbers, then its determinant is nonzero. -/

/- Unweighted companion for Lemma 55.2.1 (1): a complex square matrix with strict row diagonal dominance
has nonzero determinant. -/
#check
  (det_ne_zero_of_sum_row_lt_diag :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ},
      (∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < ‖A i i‖) → Matrix.det A ≠ 0)
