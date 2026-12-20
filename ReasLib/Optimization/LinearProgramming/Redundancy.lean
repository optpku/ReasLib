/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.MulVecOrder
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-!
# Redundancy depends on the retained inequalities

Two opposite difference inequalities force the two coordinates to agree.
With both coordinate upper bounds present, either upper bound follows from
the other and is individually redundant. After removing the second upper
bound, the first is necessary, as witnessed by a point with equal positive
coordinates.
-/

open scoped Matrix

public section

namespace LinearProgramming.RedundancyCounterexample

/-- The coefficient matrix of a four-row system in `ℝ²`, with coordinate rows
`(1, 0)` and `(0, 1)` followed by the difference rows `(1, -1)` and `(-1, 1)`. -/
@[expose] def matrix : Matrix (Fin 4) (Fin 2) ℝ :=
  !![(1 : ℝ), 0;
    0, 1;
    1, -1;
    -1, 1]

/-- The right-hand side of the four-row system is zero in every row. -/
@[expose] def rhs : Fin 4 → ℝ :=
  ![(0 : ℝ), 0, 0, 0]

/-- Row `0` of the matrix-vector product evaluates to `x 0`. -/
lemma mulVec_zero (x : Fin 2 → ℝ) :
    (matrix *ᵥ x) 0 = x 0 := by
  -- Expand the concrete first row and simplify the finite dot product.
  simp [matrix, Matrix.mulVec, dotProduct]

/-- Row `1` of the matrix-vector product evaluates to `x 1`. -/
lemma mulVec_one (x : Fin 2 → ℝ) :
    (matrix *ᵥ x) 1 = x 1 := by
  -- Expand the concrete second row and simplify the finite dot product.
  simp [matrix, Matrix.mulVec, dotProduct]

/-- Row `2` of the matrix-vector product evaluates to `x 0 - x 1`. -/
lemma mulVec_two (x : Fin 2 → ℝ) :
    (matrix *ᵥ x) 2 = x 0 - x 1 := by
  -- Expand the third row and normalize the resulting linear expression.
  ring_nf
  simp [matrix, Matrix.mulVec, dotProduct, sub_eq_add_neg]

/-- Row `3` of the matrix-vector product evaluates to `-x 0 + x 1`. -/
lemma mulVec_three (x : Fin 2 → ℝ) :
    (matrix *ᵥ x) 3 = -x 0 + x 1 := by
  -- Expand the fourth row and simplify to the intended difference form.
  simp [matrix, Matrix.mulVec, dotProduct]

/-- The last two inequalities `x 0 - x 1 ≤ 0` and `-x 0 + x 1 ≤ 0` force the two
coordinates to be equal. -/
lemma eq_of_last_two_rows (x : Fin 2 → ℝ)
    (h₂ : (matrix *ᵥ x) 2 ≤ rhs 2)
    (h₃ : (matrix *ᵥ x) 3 ≤ rhs 3) :
    x 0 = x 1 := by
  -- Rewrite the two comparison rows into scalar inequalities on the coordinates.
  rw [mulVec_two] at h₂
  rw [mulVec_three] at h₃
  simp [rhs] at h₂ h₃
  linarith

/-- After deleting row `0`, the remaining rows still imply `x 0 ≤ 0`. The difference
rows force equality of the coordinates and row `1` gives `x 1 ≤ 0`. -/
theorem row_zero_redundant :
    {x : Fin 2 → ℝ |
      matrix.submatrix
          (Subtype.val : {i // i ∈ ({0} : Set (Fin 4))ᶜ} → Fin 4) id *ᵥ x ≤
        rhs ∘
          (Subtype.val : {i // i ∈ ({0} : Set (Fin 4))ᶜ} → Fin 4)} ⊆
      {x : Fin 2 → ℝ |
        (matrix *ᵥ x) 0 ≤ rhs 0} := by
  intro x hx
  have hx' :=
    (Matrix.mulVec_le_iff_forall_not_mem
      matrix rhs ({0} : Set (Fin 4))
      x).1 hx
  have h₁ := hx' 1 (by simp)
  have h₂ := hx' 2 (by simp)
  have h₃ := hx' 3 (by simp)
  -- The equality rows identify the two coordinates, so `y ≤ 0` forces `x ≤ 0`.
  have hxy : x 0 = x 1 := eq_of_last_two_rows x h₂ h₃
  rw [mulVec_one] at h₁
  have h₁' : x 1 ≤ 0 := by
    simpa [rhs] using h₁
  simpa [mulVec_zero, rhs, hxy] using h₁'

/-- After deleting row `1`, the remaining rows still imply `x 1 ≤ 0`. The difference
rows force equality of the coordinates and row `0` gives `x 0 ≤ 0`. -/
theorem row_one_redundant :
    {x : Fin 2 → ℝ |
      matrix.submatrix
          (Subtype.val : {i // i ∈ ({1} : Set (Fin 4))ᶜ} → Fin 4) id *ᵥ x ≤
        rhs ∘
          (Subtype.val : {i // i ∈ ({1} : Set (Fin 4))ᶜ} → Fin 4)} ⊆
      {x : Fin 2 → ℝ |
        (matrix *ᵥ x) 1 ≤ rhs 1} := by
  intro x hx
  have hx' :=
    (Matrix.mulVec_le_iff_forall_not_mem
      matrix rhs ({1} : Set (Fin 4))
      x).1 hx
  have h₀ := hx' 0 (by simp)
  have h₂ := hx' 2 (by simp)
  have h₃ := hx' 3 (by simp)
  -- The same equality rows now transfer `x ≤ 0` to the conclusion `y ≤ 0`.
  have hxy : x 0 = x 1 := eq_of_last_two_rows x h₂ h₃
  rw [mulVec_zero] at h₀
  have h₀' : x 0 ≤ 0 := by
    simpa [rhs] using h₀
  simpa [mulVec_one, rhs, hxy] using h₀'

/-- After deleting rows `0` and `1`, the remaining rows no longer imply row `0`.
The vector `(1, 1)` satisfies both difference inequalities and violates `x 0 ≤ 0`. -/
theorem row_zero_not_redundant_after_removing_row_one :
    ¬ {x : Fin 2 → ℝ |
        matrix.submatrix
            (Subtype.val : {i // i ∈ ({0, 1} : Set (Fin 4))ᶜ} → Fin 4) id *ᵥ x ≤
          rhs ∘
            (Subtype.val : {i // i ∈ ({0, 1} : Set (Fin 4))ᶜ} → Fin 4)} ⊆
      {x : Fin 2 → ℝ |
        (matrix *ᵥ x) 0 ≤ rhs 0} := by
  intro h_redundant
  let x : Fin 2 → ℝ := ![1, 1]
  have h_row_two :
      (matrix *ᵥ x) 2 ≤ rhs 2 := by
    -- The witness lies on the row `x - y ≤ 0`.
    rw [mulVec_two]
    simp [x, rhs]
  have h_row_three :
      (matrix *ᵥ x) 3 ≤ rhs 3 := by
    -- The witness also lies on the row `-x + y ≤ 0`.
    rw [mulVec_three]
    simp [x, rhs]
  have h_rows :
      x ∈ {x : Fin 2 → ℝ |
        matrix.submatrix
            (Subtype.val : {i // i ∈ ({0, 1} : Set (Fin 4))ᶜ} → Fin 4) id *ᵥ x ≤
          rhs ∘
            (Subtype.val : {i // i ∈ ({0, 1} : Set (Fin 4))ᶜ} → Fin 4)} := by
    exact
      (Matrix.mulVec_le_iff_forall_not_mem
        matrix
        rhs
        ({0, 1} : Set (Fin 4))
        x).2
        (by
          intro j hj
          fin_cases j
          · exact False.elim (hj (by simp))
          · exact False.elim (hj (by simp))
          · simpa using h_row_two
          · simpa using h_row_three)
  have h_row_zero :
      (matrix *ᵥ x) 0 ≤ rhs 0 := by
    simpa using h_redundant h_rows
  -- Evaluating the deleted-row witness at row `0` yields the contradiction `1 ≤ 0`.
  rw [mulVec_zero] at h_row_zero
  have h_false : (1 : ℝ) ≤ 0 := by
    simpa [x, rhs] using h_row_zero
  norm_num at h_false

end LinearProgramming.RedundancyCounterexample
