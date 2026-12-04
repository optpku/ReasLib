/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul

/-!
# Head and tail block extensions of integer matrices

`Matrix.liftTailMatrix` adjoins an identity entry in the first coordinate,
so right multiplication fixes the first coordinate of a row and acts on
the tail by the original matrix. `Matrix.liftHeadMatrix` adjoins an identity
tail to a two-by-two matrix, acting on the first two coordinates of a row
whose tail is zero. Both extensions preserve pairs of matrices whose
product is the identity.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer
  Programming*, Section 1.5.
-/

@[expose] public section

open scoped BigOperators Matrix

variable {n : ℕ}

namespace Matrix

/-- Extend an integer square matrix by adjoining an identity entry in the first
coordinate. An empty tail gives the one-dimensional identity matrix. -/
def liftTailMatrix (S : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Fin.cons
    (Fin.cons 1 (fun _ : Fin n ↦ 0))
    (fun i ↦ Fin.cons 0 (fun j ↦ S i j))

/-- Right multiplication by a lifted tail matrix fixes the first row coordinate and applies
the original matrix to the tail. -/
theorem vecMul_liftTailMatrix
    (x : ℤ)
    (xs : Fin n → ℤ)
    (S : Matrix (Fin n) (Fin n) ℤ) :
    (Fin.cons x xs) ᵥ* liftTailMatrix S = Fin.cons x (xs ᵥ* S) := by
  -- The lifted matrix has only the identity entry in the head column and the original `S` block
  -- in the tail columns, so the row action splits cleanly into head and tail pieces.
  ext j
  cases j using Fin.cases with
  | zero =>
      simp [liftTailMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  | succ j =>
      simp [liftTailMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

/-- If two integer matrices multiply to the identity, their tail extensions do as well. -/
theorem liftTailMatrix_mul_eq_one
    {S V : Matrix (Fin n) (Fin n) ℤ}
    (hSV : S * V = 1) :
    liftTailMatrix S * liftTailMatrix V = 1 := by
  -- Entrywise, the head row and column behave like the identity and the tail block multiplies as
  -- `S * V`.
  ext i j
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero =>
          simp [liftTailMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
      | succ j =>
          simp [liftTailMatrix, Matrix.mul_apply, Fin.sum_univ_succ, eq_comm]
  | succ i =>
      cases j using Fin.cases with
      | zero =>
          simp [liftTailMatrix, Matrix.mul_apply, Fin.sum_univ_succ, eq_comm]
      | succ j =>
          simpa [liftTailMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using
            congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M i j) hSV

/-- Extending an integer `2 × 2` matrix by the identity on the tail acts only on the first two
coordinates. With an empty tail, this gives the original two-coordinate matrix. -/
def liftHeadMatrix (U : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  Fin.cons
    (Fin.cons (U 0 0) (Fin.cons (U 0 1) (fun _ : Fin n ↦ 0)))
    (Fin.cons
      (Fin.cons (U 1 0) (Fin.cons (U 1 1) (fun _ : Fin n ↦ 0)))
      (fun i ↦ Fin.cons 0 (Fin.cons 0 (fun j ↦ if i = j then 1 else 0))))

/-- If two integer `2 × 2` matrices multiply to the identity, their head extensions do as well. -/
theorem liftHeadMatrix_mul_eq_one
    {U W : Matrix (Fin 2) (Fin 2) ℤ}
    (hUW : U * W = 1) :
    liftHeadMatrix (n := n) U * liftHeadMatrix (n := n) W = 1 := by
  -- The first two coordinates multiply as `U * W`, while the remaining coordinates see only the
  -- identity tail block.
  ext i j
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero =>
          simpa [liftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ] using
            congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hUW
      | succ j =>
          cases j using Fin.cases with
          | zero =>
              simpa [liftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ] using
                congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hUW
          | succ j =>
              have hzero : ¬ (0 : Fin (n + 2)) = j.succ.succ := by
                simpa [eq_comm] using (Fin.succ_ne_zero j.succ)
              simp [liftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hzero]
  | succ i =>
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero =>
              simpa [liftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ] using
                congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hUW
          | succ j =>
              cases j using Fin.cases with
              | zero =>
                  simpa [liftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ] using
                    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) hUW
              | succ j =>
                  have hone : ¬ (1 : Fin (n + 2)) = j.succ.succ := by
                    simpa [eq_comm, Fin.succ_zero_eq_one] using (Fin.succ_succ_ne_one j)
                  simp [liftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hone]
      | succ i =>
          cases j using Fin.cases with
          | zero =>
              have hone : ¬ i.succ.succ = (1 : Fin (n + 2)) := by
                simpa [Fin.succ_zero_eq_one] using (Fin.succ_succ_ne_one i)
              simp [liftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hone]
          | succ j =>
              cases j using Fin.cases with
              | zero =>
                  have hone : ¬ i.succ.succ = (1 : Fin (n + 2)) := by
                    simpa [Fin.succ_zero_eq_one] using (Fin.succ_succ_ne_one i)
                  simp [liftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hone]
              | succ j =>
                  by_cases hij : i = j
                  · subst hij
                    simp [liftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
                  · simp [liftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ, hij]

/-- On an integer row with zero tail, right multiplication by the head extension applies the
`2 × 2` matrix to the first two coordinates and leaves the tail zero. -/
theorem vecMul_liftHeadMatrix
    (x g : ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℤ) :
    (Fin.cons x (Fin.cons g (fun _ : Fin n ↦ 0))) ᵥ* liftHeadMatrix (n := n) U =
      Fin.cons (((![x, g] : Fin 2 → ℤ) ᵥ* U) 0)
        (Fin.cons (((![x, g] : Fin 2 → ℤ) ᵥ* U) 1) (fun _ : Fin n ↦ 0)) := by
  -- Only the first two coordinates of the input are nonzero, so the lifted matrix reproduces the
  -- `2 × 2` row action on that active block.
  ext j
  cases j using Fin.cases with
  | zero =>
      simp [liftHeadMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  | succ j =>
      cases j using Fin.cases with
      | zero =>
          simp [liftHeadMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
      | succ j =>
          simp [liftHeadMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

end Matrix

end
