/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# First differences on a finite path

`Matrix.pathDifference n` maps `n` interior values to the `n + 1` successive
differences obtained by putting a zero at each boundary. Its first row gives the
first interior value, its last row gives the negative of the last interior
value, and its other rows take adjacent differences. The matrix-vector map is
injective. The transpose takes predecessor-minus-successor differences of
values on `Fin (n + 1)`, and left multiplication by a diagonal matrix weights
the rows individually.
-/

public section

namespace Matrix

/-- The discrete first-difference matrix with homogeneous Dirichlet boundary behavior on
`Fin (n + 1)` and interior-state columns indexed by `Fin n`. -/
@[expose] def pathDifference (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  fun i j ↦
    if i = Fin.castSucc j then
      1
    else if i = j.succ then
      -1
    else
      0

/-- The entrywise bidiagonal formula for `pathDifference`. -/
theorem pathDifference_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    pathDifference n i j =
      if i = Fin.castSucc j then
        1
      else if i = j.succ then
        -1
      else
        0 := by
  -- This theorem just restates the defining bidiagonal formula.
  rfl

/-- Left multiplication by `Matrix.diagonal κ` rescales row `k` of `pathDifference`
by `κ k`, giving signed weights at the two nonzero positions in each column. -/
theorem diagonal_mul_pathDifference_apply
    (n : ℕ) (κ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (j : Fin n) :
    (Matrix.diagonal κ * pathDifference n) k j =
      if k = j.castSucc then
        κ k
      else if k = j.succ then
        -κ k
      else
        0 := by
  rw [Matrix.diagonal_mul]
  simp [pathDifference_apply, mul_ite]

/-- The transpose of `pathDifference` computes the signed edge differences of a grid function,
subtracting the value at the successor from the value at the predecessor. -/
theorem pathDifference_transpose_mulVec_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (j : Fin n) :
    Matrix.mulVec (Matrix.transpose (pathDifference n)) x j =
      x (Fin.castSucc j) - x j.succ := by
  -- Expand the transpose action and isolate the two nonzero entries of the bidiagonal column.
  rw [Matrix.mulVec_apply_eq_sum]
  have hcastSucc : Fin.castSucc j ≠ j.succ := by
    exact ne_of_lt Fin.castSucc_lt_succ
  let f : Fin (n + 1) → ℝ :=
    fun i ↦ if i = Fin.castSucc j then x i else if i = j.succ then -x i else 0
  have hzero :
      Finset.sum ((Finset.univ.erase j.succ).erase (Fin.castSucc j)) f = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases Finset.mem_erase.mp hi with ⟨hi_castSucc, hi⟩
    rcases Finset.mem_erase.mp hi with ⟨hi_succ, _⟩
    simp [hi_castSucc, hi_succ]
  have hsumRewrite :
      (∑ i : Fin (n + 1), (pathDifference n).transpose j i * x i) = ∑ i : Fin (n + 1), f i := by
    refine congrArg (fun g : Fin (n + 1) → ℝ => ∑ i, g i) ?_
    funext i
    simp [f, Matrix.transpose_apply, pathDifference]
  rw [hsumRewrite]
  rw [← Finset.univ.add_sum_erase f (Finset.mem_univ j.succ)]
  rw [← (Finset.univ.erase j.succ).add_sum_erase f
      (show Fin.castSucc j ∈ Finset.univ.erase j.succ by simp [hcastSucc])]
  have hsuccCast : j.succ ≠ j.castSucc := hcastSucc.symm
  simp [f, hsuccCast, hzero, sub_eq_add_neg, add_comm]

/-- At edge `j`, the negative mesh-scaled product of the transposed path-difference
entries for `u` and `z` equals the product of their signed adjacent differences,
scaled by the same factor `-(n + 1)`. -/
theorem pathDifference_transpose_mulVec_neg_scaled_mul_apply
    (n : ℕ) (u z : Fin (n + 1) → ℝ) (j : Fin n) :
    -((n + 1 : ℝ) * Matrix.mulVec (Matrix.transpose (pathDifference n)) u j *
        Matrix.mulVec (Matrix.transpose (pathDifference n)) z j) =
      -((n + 1 : ℝ) * (u (Fin.castSucc j) - u j.succ) *
        (z (Fin.castSucc j) - z j.succ)) := by
  simp [pathDifference_transpose_mulVec_apply]

/-- The first row of `pathDifference` extracts the left
boundary value. -/
theorem pathDifference_mulVec_apply_zero (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Matrix.mulVec (pathDifference (n + 1)) x 0 = x 0 := by
  -- Only the first column contributes to the top row of the bidiagonal matrix.
  rw [Matrix.mulVec_apply_eq_sum]
  have hzero : ∀ i : Fin (n + 1), i ≠ 0 → pathDifference (n + 1) 0 i * x i = 0 := by
    intro i hi
    grind [pathDifference]
  convert! Finset.sum_eq_single 0 (fun i _ hi ↦ hzero i hi) _ using 1 <;> simp [pathDifference]

/-- The interior rows of `pathDifference` compute adjacent backward differences. -/
theorem pathDifference_mulVec_apply_succ (n : ℕ) (x : Fin (n + 1) → ℝ) (j : Fin n) :
    Matrix.mulVec (pathDifference (n + 1)) x (Fin.castSucc j).succ = x j.succ - x j.castSucc := by
  -- The row indexed by `(Fin.castSucc j).succ` has exactly the entries `-1` at `j.castSucc`
  -- and `1` at `j.succ`.
  rw [Matrix.mulVec_apply_eq_sum]
  have hcastSucc : Fin.castSucc j ≠ j.succ := by
    exact ne_of_lt Fin.castSucc_lt_succ
  let f : Fin (n + 1) → ℝ :=
    fun i ↦ if i = Fin.castSucc j then -x i else if i = j.succ then x i else 0
  have hzero :
      Finset.sum ((Finset.univ.erase j.succ).erase (Fin.castSucc j)) f = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases Finset.mem_erase.mp hi with ⟨hi_castSucc, hi⟩
    rcases Finset.mem_erase.mp hi with ⟨hi_succ, _⟩
    simp [hi_castSucc, hi_succ]
  have hsumRewrite :
      (∑ i : Fin (n + 1), pathDifference (n + 1) (Fin.castSucc j).succ i * x i) =
        ∑ i : Fin (n + 1), f i := by
    refine congrArg (fun g : Fin (n + 1) → ℝ => ∑ i, g i) ?_
    funext i
    by_cases hiCast : i = Fin.castSucc j
    · grind [pathDifference]
    · by_cases hiSucc : i = j.succ
      · grind [pathDifference]
      · grind [pathDifference]
  rw [hsumRewrite]
  rw [← Finset.univ.add_sum_erase f (Finset.mem_univ j.succ)]
  rw [← (Finset.univ.erase j.succ).add_sum_erase f
      (show Fin.castSucc j ∈ Finset.univ.erase j.succ by simp [hcastSucc])]
  have hsuccCast : j.succ ≠ j.castSucc := hcastSucc.symm
  simp [f, hsuccCast, hzero, sub_eq_add_neg]

/-- The last row of `pathDifference` extracts the negated
right boundary value. -/
theorem pathDifference_mulVec_apply_last (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Matrix.mulVec (pathDifference (n + 1)) x (Fin.last (n + 1)) = -x (Fin.last n) := by
  -- Only the last column contributes to the terminal row of the bidiagonal matrix.
  rw [Matrix.mulVec_apply_eq_sum]
  let f : Fin (n + 1) → ℝ := fun i ↦ if i = Fin.last n then -x i else 0
  have hsumRewrite :
      (∑ i : Fin (n + 1), pathDifference (n + 1) (Fin.last (n + 1)) i * x i) =
        ∑ i : Fin (n + 1), f i := by
    refine congrArg (fun g : Fin (n + 1) → ℝ => ∑ i, g i) ?_
    funext i
    by_cases hi : i = Fin.last n
    · grind [pathDifference]
    · grind [pathDifference]
  rw [hsumRewrite]
  rw [← Finset.univ.add_sum_erase f (Finset.mem_univ (Fin.last n))]
  simp [f]

/-- The discrete first-difference matrix has trivial kernel, so
its `mulVec` action is injective. -/
theorem pathDifference_mulVec_injective (n : ℕ) :
    Function.Injective (pathDifference n).mulVec := by
  -- Recover the coordinates recursively from the boundary value and the adjacent differences.
  intro x y hxy
  cases n with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ n =>
      funext i
      induction i using Fin.induction with
      | zero =>
          have hrow := congrFun hxy 0
          simpa [pathDifference_mulVec_apply_zero] using hrow
      | succ j ih =>
          have hrow := congrFun hxy (Fin.castSucc j).succ
          have hstep : x j.succ - x j.castSucc = y j.succ - y j.castSucc := by
            simpa [pathDifference_mulVec_apply_succ] using hrow
          linarith

end Matrix
