/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, Ziyu Wang, Zaiwen Wen
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Swap
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Elementary matrices

Multiplication on the left acts on rows and multiplication on the right acts
on columns. Both operations use the same swaps, sign changes and transvections.
-/

@[expose] public section

namespace Matrix

variable {R ι : Type*} [CommRing R] [DecidableEq ι]

/-- Negate coordinate `i`, leaving all other coordinates unchanged. -/
def signChange (i : ι) : Matrix ι ι R :=
  fun r c ↦ if r = c then if r = i then (-1 : R) else 1 else 0

/-- A sign change is diagonal with exactly one distinguished entry. -/
lemma signChange_eq_diagonal (i : ι) :
    signChange i = diagonal (fun j => if j = i then (-1 : R) else 1) := by
  ext r c
  rfl

variable [Fintype ι]

/-- A sign change is an involution. -/
lemma signChange_mul_self (i : ι) :
    signChange i * signChange i = (1 : Matrix ι ι R) := by
  rw [signChange_eq_diagonal, diagonal_mul_diagonal]
  ext r c
  by_cases hrc : r = c
  · subst c
    by_cases hri : r = i <;> simp [hri]
  · simp [hrc]

/-- A swap has unit determinant, also when both indices coincide. -/
theorem isUnit_det_swap (i j : ι) : IsUnit (swap R i j).det := by
  have h : (swap R i j).det * (swap R i j).det = 1 := by
    simpa only [det_mul, det_one] using congrArg det (swap_mul_self (R := R) i j)
  exact IsUnit.of_mul_eq_one _ h

/-- Scaling one row of the identity by `-1` computes the determinant. -/
theorem det_signChange (i : ι) : (signChange (R := R) i).det = -1 := by
  have hneg :
      signChange i =
        (1 : Matrix ι ι R).updateRow i
          ((-1 : R) • (1 : Matrix ι ι R) i) := by
    ext r k
    by_cases hri : r = i
    · subst r
      by_cases hik : i = k
      · subst k
        simp [signChange]
      · simp [signChange, hik]
    · by_cases hrk : r = k
      · subst k
        simp [signChange, hri]
      · simp [signChange, hri, hrk]
  rw [hneg, det_updateRow_smul, updateRow_eq_self, det_one, mul_one]

/-- A sign change has unit determinant. -/
theorem isUnit_det_signChange (i : ι) : IsUnit (signChange (R := R) i).det :=
  by rw [det_signChange]; exact isUnit_neg_one

/-- A transvection between distinct indices has unit determinant. -/
theorem isUnit_det_transvection (i j : ι) (c : R) (h : i ≠ j) :
    IsUnit (transvection i j c).det := by
  rw [det_transvection_of_ne i j h c]
  exact isUnit_one

/-- The three kinds of elementary unimodular matrices. -/
def IsElementaryUnimodular (M : Matrix ι ι R) : Prop :=
  (∃ i j : ι, i ≠ j ∧ M = swap R i j) ∨
    (∃ i : ι, M = signChange i) ∨
      ∃ i j : ι, ∃ c : R, i ≠ j ∧ M = transvection i j c

/-- All elementary matrices have unit determinant. -/
theorem IsElementaryUnimodular.isUnit_det {M : Matrix ι ι R}
    (h : IsElementaryUnimodular M) : IsUnit M.det := by
  rcases h with ⟨i, j, _, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, c, hij, rfl⟩
  · exact isUnit_det_swap i j
  · exact isUnit_det_signChange i
  · exact isUnit_det_transvection i j c hij

end Matrix
