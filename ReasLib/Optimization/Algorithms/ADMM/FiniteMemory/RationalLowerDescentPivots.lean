/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.LowerDescentEntries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# LDL pivots for lower-endpoint descent

At the lower endpoint of each of the four finite-memory cases, the rational
descent matrix comes with candidate LDL factors. The recurrence identities
verify those factors entry by entry and establish the pivot bound
`1 / 10000000` in every case.
-/

public section

open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 6400000

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Descent

/-- Each diagonal pivot in the lower-endpoint descent table is the corresponding matrix
diagonal entry minus the sum of squared lower entries weighted by earlier pivots. -/
theorem pivotRecurrence (i : Fin 3 × Fin 2) :
    candidateD i = candidateK i i - ∑ r : Fin 3 × Fin 2,
      if coordinateRank r < coordinateRank i then
        candidateL i r ^ 2 * candidateD r else 0 := by
  fin_cases i <;> norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- When the row has strictly higher rank than the column, the lower-table entry is the
matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence (i j : Fin 3 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 3 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  fin_cases i <;> fin_cases j <;> norm_num [coordinateRank] at h
  all_goals norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Every computed rational LDL pivot of the lower-endpoint descent matrix for the
memory-two ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD _
    pivotRecurrence lowerRecurrence ?_
  intro i
  fin_cases i <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Descent

set_option linter.unusedSimpArgs false

/-- At scalar rank 0, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence0 :
    candidateD (0, 0) = candidateK (0, 0) (0, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
        candidateL (0, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 0 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence0 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 0) =
      (candidateK j (0, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 0) r * candidateD r else 0) / candidateD (0, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 1, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence1 :
    candidateD (0, 1) = candidateK (0, 1) (0, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
        candidateL (0, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 1 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence1 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 1) =
      (candidateK j (0, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 1) r * candidateD r else 0) / candidateD (0, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 2, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence2 :
    candidateD (1, 0) = candidateK (1, 0) (1, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
        candidateL (1, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 2 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence2 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 0) =
      (candidateK j (1, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 0) r * candidateD r else 0) / candidateD (1, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 3, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence3 :
    candidateD (1, 1) = candidateK (1, 1) (1, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
        candidateL (1, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 3 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence3 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 1) =
      (candidateK j (1, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 1) r * candidateD r else 0) / candidateD (1, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 4, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence4 :
    candidateD (2, 0) = candidateK (2, 0) (2, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
        candidateL (2, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 4 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence4 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 0) =
      (candidateK j (2, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 0) r * candidateD r else 0) / candidateD (2, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 5, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence5 :
    candidateD (2, 1) = candidateK (2, 1) (2, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
        candidateL (2, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 5 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence5 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 1) =
      (candidateK j (2, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 1) r * candidateD r else 0) / candidateD (2, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 6, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence6 :
    candidateD (3, 0) = candidateK (3, 0) (3, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
        candidateL (3, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 6 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence6 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 0) =
      (candidateK j (3, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 0) r * candidateD r else 0) / candidateD (3, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 7, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence7 :
    candidateD (3, 1) = candidateK (3, 1) (3, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
        candidateL (3, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 7 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence7 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 1) =
      (candidateK j (3, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 1) r * candidateD r else 0) / candidateD (3, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 8, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence8 :
    candidateD (4, 0) = candidateK (4, 0) (4, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
        candidateL (4, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 8 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence8 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 0) =
      (candidateK j (4, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 0) r * candidateD r else 0) / candidateD (4, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 9, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence9 :
    candidateD (4, 1) = candidateK (4, 1) (4, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
        candidateL (4, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 9 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence9 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 1) =
      (candidateK j (4, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 1) r * candidateD r else 0) / candidateD (4, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 10, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence10 :
    candidateD (5, 0) = candidateK (5, 0) (5, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
        candidateL (5, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 10 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence10 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 0) =
      (candidateK j (5, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 0) r * candidateD r else 0) / candidateD (5, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 11, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence11 :
    candidateD (5, 1) = candidateK (5, 1) (5, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
        candidateL (5, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 11 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence11 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 1) =
      (candidateK j (5, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 1) r * candidateD r else 0) / candidateD (5, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 12, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence12 :
    candidateD (6, 0) = candidateK (6, 0) (6, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
        candidateL (6, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 12 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence12 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 0) =
      (candidateK j (6, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 0) r * candidateD r else 0) / candidateD (6, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 13, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence13 :
    candidateD (6, 1) = candidateK (6, 1) (6, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
        candidateL (6, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 13 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence13 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 1) =
      (candidateK j (6, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 1) r * candidateD r else 0) / candidateD (6, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 14, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence14 :
    candidateD (7, 0) = candidateK (7, 0) (7, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
        candidateL (7, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 14 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence14 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 0) =
      (candidateK j (7, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 0) r * candidateD r else 0) / candidateD (7, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 15, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence15 :
    candidateD (7, 1) = candidateK (7, 1) (7, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
        candidateL (7, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 15 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence15 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 1) =
      (candidateK j (7, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 1) r * candidateD r else 0) / candidateD (7, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 16, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence16 :
    candidateD (8, 0) = candidateK (8, 0) (8, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
        candidateL (8, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 16 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence16 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 0) =
      (candidateK j (8, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 0) r * candidateD r else 0) / candidateD (8, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 17, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by the earlier pivots. -/
theorem pivotRecurrence17 :
    candidateD (8, 1) = candidateK (8, 1) (8, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
        candidateL (8, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- For column rank 17 and any row of strictly higher rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence17 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 1) =
      (candidateK j (8, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 1) r * candidateD r else 0) / candidateD (8, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Every computed rational LDL pivot of the memory-eight lower-endpoint
descent matrix strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  apply positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
  · intro i
    fin_cases i
    · exact pivotRecurrence0
    · exact pivotRecurrence1
    · exact pivotRecurrence2
    · exact pivotRecurrence3
    · exact pivotRecurrence4
    · exact pivotRecurrence5
    · exact pivotRecurrence6
    · exact pivotRecurrence7
    · exact pivotRecurrence8
    · exact pivotRecurrence9
    · exact pivotRecurrence10
    · exact pivotRecurrence11
    · exact pivotRecurrence12
    · exact pivotRecurrence13
    · exact pivotRecurrence14
    · exact pivotRecurrence15
    · exact pivotRecurrence16
    · exact pivotRecurrence17
  · intro i j h
    fin_cases i
    · exact lowerRecurrence0 j h
    · exact lowerRecurrence1 j h
    · exact lowerRecurrence2 j h
    · exact lowerRecurrence3 j h
    · exact lowerRecurrence4 j h
    · exact lowerRecurrence5 j h
    · exact lowerRecurrence6 j h
    · exact lowerRecurrence7 j h
    · exact lowerRecurrence8 j h
    · exact lowerRecurrence9 j h
    · exact lowerRecurrence10 j h
    · exact lowerRecurrence11 j h
    · exact lowerRecurrence12 j h
    · exact lowerRecurrence13 j h
    · exact lowerRecurrence14 j h
    · exact lowerRecurrence15 j h
    · exact lowerRecurrence16 j h
    · exact lowerRecurrence17 j h
  · intro i
    fin_cases i <;> norm_num [coordinateRank]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Descent

set_option linter.unusedSimpArgs false

/-- At scalar rank 0, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence0 :
    candidateD (0, 0) = candidateK (0, 0) (0, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 0) : Fin 7 × Fin 2) then
        candidateL (0, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 0 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence0 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((0, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (0, 0) =
      (candidateK j (0, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (0, 0) r * candidateD r else 0) / candidateD (0, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 1, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence1 :
    candidateD (0, 1) = candidateK (0, 1) (0, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 1) : Fin 7 × Fin 2) then
        candidateL (0, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 1 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence1 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((0, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (0, 1) =
      (candidateK j (0, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (0, 1) r * candidateD r else 0) / candidateD (0, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 2, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence2 :
    candidateD (1, 0) = candidateK (1, 0) (1, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 0) : Fin 7 × Fin 2) then
        candidateL (1, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 2 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence2 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((1, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (1, 0) =
      (candidateK j (1, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (1, 0) r * candidateD r else 0) / candidateD (1, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 3, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence3 :
    candidateD (1, 1) = candidateK (1, 1) (1, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 1) : Fin 7 × Fin 2) then
        candidateL (1, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 3 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence3 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((1, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (1, 1) =
      (candidateK j (1, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (1, 1) r * candidateD r else 0) / candidateD (1, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 4, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence4 :
    candidateD (2, 0) = candidateK (2, 0) (2, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 0) : Fin 7 × Fin 2) then
        candidateL (2, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 4 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence4 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((2, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (2, 0) =
      (candidateK j (2, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (2, 0) r * candidateD r else 0) / candidateD (2, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 5, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence5 :
    candidateD (2, 1) = candidateK (2, 1) (2, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 1) : Fin 7 × Fin 2) then
        candidateL (2, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 5 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence5 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((2, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (2, 1) =
      (candidateK j (2, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (2, 1) r * candidateD r else 0) / candidateD (2, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 6, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence6 :
    candidateD (3, 0) = candidateK (3, 0) (3, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 0) : Fin 7 × Fin 2) then
        candidateL (3, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 6 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence6 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((3, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (3, 0) =
      (candidateK j (3, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (3, 0) r * candidateD r else 0) / candidateD (3, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 7, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence7 :
    candidateD (3, 1) = candidateK (3, 1) (3, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 1) : Fin 7 × Fin 2) then
        candidateL (3, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 7 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence7 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((3, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (3, 1) =
      (candidateK j (3, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (3, 1) r * candidateD r else 0) / candidateD (3, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 8, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence8 :
    candidateD (4, 0) = candidateK (4, 0) (4, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 0) : Fin 7 × Fin 2) then
        candidateL (4, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 8 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence8 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((4, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (4, 0) =
      (candidateK j (4, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (4, 0) r * candidateD r else 0) / candidateD (4, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 9, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence9 :
    candidateD (4, 1) = candidateK (4, 1) (4, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 1) : Fin 7 × Fin 2) then
        candidateL (4, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 9 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence9 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((4, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (4, 1) =
      (candidateK j (4, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (4, 1) r * candidateD r else 0) / candidateD (4, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 10, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence10 :
    candidateD (5, 0) = candidateK (5, 0) (5, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 0) : Fin 7 × Fin 2) then
        candidateL (5, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 10 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence10 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((5, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (5, 0) =
      (candidateK j (5, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (5, 0) r * candidateD r else 0) / candidateD (5, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 11, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence11 :
    candidateD (5, 1) = candidateK (5, 1) (5, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 1) : Fin 7 × Fin 2) then
        candidateL (5, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 11 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence11 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((5, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (5, 1) =
      (candidateK j (5, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (5, 1) r * candidateD r else 0) / candidateD (5, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 12, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence12 :
    candidateD (6, 0) = candidateK (6, 0) (6, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 0) : Fin 7 × Fin 2) then
        candidateL (6, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 12 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence12 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((6, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (6, 0) =
      (candidateK j (6, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (6, 0) r * candidateD r else 0) / candidateD (6, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- At scalar rank 13, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence13 :
    candidateD (6, 1) = candidateK (6, 1) (6, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 1) : Fin 7 × Fin 2) then
        candidateL (6, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- For column rank 13 and a row of strictly greater rank, the lower entry equals
the matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence13 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((6, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (6, 1) =
      (candidateK j (6, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (6, 1) r * candidateD r else 0) / candidateD (6, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h

/-- Every computed rational LDL pivot of the lower-endpoint descent matrix for the
memory-six ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  apply positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
  · intro i
    fin_cases i
    · exact pivotRecurrence0
    · exact pivotRecurrence1
    · exact pivotRecurrence2
    · exact pivotRecurrence3
    · exact pivotRecurrence4
    · exact pivotRecurrence5
    · exact pivotRecurrence6
    · exact pivotRecurrence7
    · exact pivotRecurrence8
    · exact pivotRecurrence9
    · exact pivotRecurrence10
    · exact pivotRecurrence11
    · exact pivotRecurrence12
    · exact pivotRecurrence13
  · intro i j h
    fin_cases i
    · exact lowerRecurrence0 j h
    · exact lowerRecurrence1 j h
    · exact lowerRecurrence2 j h
    · exact lowerRecurrence3 j h
    · exact lowerRecurrence4 j h
    · exact lowerRecurrence5 j h
    · exact lowerRecurrence6 j h
    · exact lowerRecurrence7 j h
    · exact lowerRecurrence8 j h
    · exact lowerRecurrence9 j h
    · exact lowerRecurrence10 j h
    · exact lowerRecurrence11 j h
    · exact lowerRecurrence12 j h
    · exact lowerRecurrence13 j h
  · intro i
    fin_cases i <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Descent

set_option linter.unusedSimpArgs false

/-- At scalar rank 0, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence0 :
    candidateD (0, 0) = candidateK (0, 0) (0, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
        candidateL (0, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 0 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence0 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 0) =
      (candidateK j (0, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 0) r * candidateD r else 0) / candidateD (0, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 1, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence1 :
    candidateD (0, 1) = candidateK (0, 1) (0, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
        candidateL (0, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 1 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence1 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 1) =
      (candidateK j (0, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 1) r * candidateD r else 0) / candidateD (0, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 2, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence2 :
    candidateD (1, 0) = candidateK (1, 0) (1, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
        candidateL (1, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 2 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence2 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 0) =
      (candidateK j (1, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 0) r * candidateD r else 0) / candidateD (1, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 3, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence3 :
    candidateD (1, 1) = candidateK (1, 1) (1, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
        candidateL (1, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 3 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence3 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 1) =
      (candidateK j (1, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 1) r * candidateD r else 0) / candidateD (1, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 4, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence4 :
    candidateD (2, 0) = candidateK (2, 0) (2, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
        candidateL (2, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 4 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence4 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 0) =
      (candidateK j (2, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 0) r * candidateD r else 0) / candidateD (2, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 5, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence5 :
    candidateD (2, 1) = candidateK (2, 1) (2, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
        candidateL (2, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 5 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence5 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 1) =
      (candidateK j (2, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 1) r * candidateD r else 0) / candidateD (2, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 6, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence6 :
    candidateD (3, 0) = candidateK (3, 0) (3, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
        candidateL (3, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 6 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence6 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 0) =
      (candidateK j (3, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 0) r * candidateD r else 0) / candidateD (3, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 7, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence7 :
    candidateD (3, 1) = candidateK (3, 1) (3, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
        candidateL (3, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 7 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence7 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 1) =
      (candidateK j (3, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 1) r * candidateD r else 0) / candidateD (3, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 8, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence8 :
    candidateD (4, 0) = candidateK (4, 0) (4, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
        candidateL (4, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 8 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence8 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 0) =
      (candidateK j (4, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 0) r * candidateD r else 0) / candidateD (4, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 9, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence9 :
    candidateD (4, 1) = candidateK (4, 1) (4, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
        candidateL (4, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 9 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence9 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 1) =
      (candidateK j (4, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 1) r * candidateD r else 0) / candidateD (4, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 10, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence10 :
    candidateD (5, 0) = candidateK (5, 0) (5, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
        candidateL (5, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 10 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence10 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 0) =
      (candidateK j (5, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 0) r * candidateD r else 0) / candidateD (5, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 11, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence11 :
    candidateD (5, 1) = candidateK (5, 1) (5, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
        candidateL (5, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 11 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence11 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 1) =
      (candidateK j (5, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 1) r * candidateD r else 0) / candidateD (5, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 12, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence12 :
    candidateD (6, 0) = candidateK (6, 0) (6, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
        candidateL (6, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 12 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence12 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 0) =
      (candidateK j (6, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 0) r * candidateD r else 0) / candidateD (6, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 13, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence13 :
    candidateD (6, 1) = candidateK (6, 1) (6, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
        candidateL (6, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 13 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence13 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 1) =
      (candidateK j (6, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 1) r * candidateD r else 0) / candidateD (6, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 14, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence14 :
    candidateD (7, 0) = candidateK (7, 0) (7, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
        candidateL (7, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 14 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence14 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 0) =
      (candidateK j (7, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 0) r * candidateD r else 0) / candidateD (7, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 15, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence15 :
    candidateD (7, 1) = candidateK (7, 1) (7, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
        candidateL (7, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 15 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence15 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 1) =
      (candidateK j (7, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 1) r * candidateD r else 0) / candidateD (7, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 16, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence16 :
    candidateD (8, 0) = candidateK (8, 0) (8, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
        candidateL (8, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 16 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence16 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 0) =
      (candidateK j (8, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 0) r * candidateD r else 0) / candidateD (8, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- At scalar rank 17, the diagonal pivot equals the matrix diagonal entry minus
the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence17 :
    candidateD (8, 1) = candidateK (8, 1) (8, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
        candidateL (8, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At column rank 17 and for a row of strictly higher rank, the lower entry is the
matrix entry minus the sum of products of the two lower entries weighted by pivots
at strictly earlier ranks, divided by the column pivot. -/
theorem lowerRecurrence17 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 1) =
      (candidateK j (8, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 1) r * candidateD r else 0) / candidateD (8, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- Every computed rational LDL pivot of the lower-endpoint descent matrix for the
memory-eight ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  apply positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
  · intro i
    fin_cases i
    · exact pivotRecurrence0
    · exact pivotRecurrence1
    · exact pivotRecurrence2
    · exact pivotRecurrence3
    · exact pivotRecurrence4
    · exact pivotRecurrence5
    · exact pivotRecurrence6
    · exact pivotRecurrence7
    · exact pivotRecurrence8
    · exact pivotRecurrence9
    · exact pivotRecurrence10
    · exact pivotRecurrence11
    · exact pivotRecurrence12
    · exact pivotRecurrence13
    · exact pivotRecurrence14
    · exact pivotRecurrence15
    · exact pivotRecurrence16
    · exact pivotRecurrence17
  · intro i j h
    fin_cases i
    · exact lowerRecurrence0 j h
    · exact lowerRecurrence1 j h
    · exact lowerRecurrence2 j h
    · exact lowerRecurrence3 j h
    · exact lowerRecurrence4 j h
    · exact lowerRecurrence5 j h
    · exact lowerRecurrence6 j h
    · exact lowerRecurrence7 j h
    · exact lowerRecurrence8 j h
    · exact lowerRecurrence9 j h
    · exact lowerRecurrence10 j h
    · exact lowerRecurrence11 j h
    · exact lowerRecurrence12 j h
    · exact lowerRecurrence13 j h
    · exact lowerRecurrence14 j h
    · exact lowerRecurrence15 j h
    · exact lowerRecurrence16 j h
    · exact lowerRecurrence17 j h
  · intro i
    fin_cases i <;> norm_num [coordinateRank]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Descent
