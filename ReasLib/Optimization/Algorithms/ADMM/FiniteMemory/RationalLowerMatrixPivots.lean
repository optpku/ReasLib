/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries

/-!
# Exact LDL pivots for the fourth certificate's lower endpoint

The tabulated diagonal pivots and strict lower columns satisfy the unpivoted
LDL recurrences in scalar coordinate order. Each step subtracts contributions
from earlier columns weighted by their pivots. The verified recurrence gives
the candidate lower matrix a uniform pivot bound of `1 / 10000000`.
-/

public section

set_option maxRecDepth 4096
set_option maxHeartbeats 6400000

open scoped BigOperators

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower

/-- Diagonal recurrence for every coordinate of the lower certificate. -/
theorem pivotRecurrence (i : Fin 9 × Fin 2) :
    candidateD i = candidateK i i - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank i then
        candidateL i r ^ 2 * candidateD r else 0 := by
  revert i
  decide +kernel

/-- For a row of strictly greater rank than the column, the lower entry is the matrix entry
minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence (i j : Fin 9 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  revert i j h
  decide +kernel

/-- LDL pivot recurrence at scalar coordinate 0, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence0 : type_of% (pivotRecurrence (0, 0)) := pivotRecurrence (0, 0)

/-- LDL lower-column recurrence at scalar coordinate 0 for rows of strictly greater rank. -/
theorem lower_column_recurrence0 : type_of% (lowerRecurrence (0, 0)) := lowerRecurrence (0, 0)

/-- LDL pivot recurrence at scalar coordinate 1, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence1 : type_of% (pivotRecurrence (0, 1)) := pivotRecurrence (0, 1)

/-- LDL lower-column recurrence at scalar coordinate 1 for rows of strictly greater rank. -/
theorem lower_column_recurrence1 : type_of% (lowerRecurrence (0, 1)) := lowerRecurrence (0, 1)

/-- LDL pivot recurrence at scalar coordinate 2, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence2 : type_of% (pivotRecurrence (1, 0)) := pivotRecurrence (1, 0)

/-- LDL lower-column recurrence at scalar coordinate 2 for rows of strictly greater rank. -/
theorem lower_column_recurrence2 : type_of% (lowerRecurrence (1, 0)) := lowerRecurrence (1, 0)

/-- LDL pivot recurrence at scalar coordinate 3, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence3 : type_of% (pivotRecurrence (1, 1)) := pivotRecurrence (1, 1)

/-- LDL lower-column recurrence at scalar coordinate 3 for rows of strictly greater rank. -/
theorem lower_column_recurrence3 : type_of% (lowerRecurrence (1, 1)) := lowerRecurrence (1, 1)

/-- LDL pivot recurrence at scalar coordinate 4, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence4 : type_of% (pivotRecurrence (2, 0)) := pivotRecurrence (2, 0)

/-- LDL lower-column recurrence at scalar coordinate 4 for rows of strictly greater rank. -/
theorem lower_column_recurrence4 : type_of% (lowerRecurrence (2, 0)) := lowerRecurrence (2, 0)

/-- LDL pivot recurrence at scalar coordinate 5, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence5 : type_of% (pivotRecurrence (2, 1)) := pivotRecurrence (2, 1)

/-- LDL lower-column recurrence at scalar coordinate 5 for rows of strictly greater rank. -/
theorem lower_column_recurrence5 : type_of% (lowerRecurrence (2, 1)) := lowerRecurrence (2, 1)

/-- LDL pivot recurrence at scalar coordinate 6, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence6 : type_of% (pivotRecurrence (3, 0)) := pivotRecurrence (3, 0)

/-- LDL lower-column recurrence at scalar coordinate 6 for rows of strictly greater rank. -/
theorem lower_column_recurrence6 : type_of% (lowerRecurrence (3, 0)) := lowerRecurrence (3, 0)

/-- LDL pivot recurrence at scalar coordinate 7, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence7 : type_of% (pivotRecurrence (3, 1)) := pivotRecurrence (3, 1)

/-- LDL lower-column recurrence at scalar coordinate 7 for rows of strictly greater rank. -/
theorem lower_column_recurrence7 : type_of% (lowerRecurrence (3, 1)) := lowerRecurrence (3, 1)

/-- LDL pivot recurrence at scalar coordinate 8, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence8 : type_of% (pivotRecurrence (4, 0)) := pivotRecurrence (4, 0)

/-- LDL lower-column recurrence at scalar coordinate 8 for rows of strictly greater rank. -/
theorem lower_column_recurrence8 : type_of% (lowerRecurrence (4, 0)) := lowerRecurrence (4, 0)

/-- LDL pivot recurrence at scalar coordinate 9, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence9 : type_of% (pivotRecurrence (4, 1)) := pivotRecurrence (4, 1)

/-- LDL lower-column recurrence at scalar coordinate 9 for rows of strictly greater rank. -/
theorem lower_column_recurrence9 : type_of% (lowerRecurrence (4, 1)) := lowerRecurrence (4, 1)

/-- LDL pivot recurrence at scalar coordinate 10, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence10 : type_of% (pivotRecurrence (5, 0)) := pivotRecurrence (5, 0)

/-- LDL lower-column recurrence at scalar coordinate 10 for rows of strictly greater rank. -/
theorem lower_column_recurrence10 : type_of% (lowerRecurrence (5, 0)) := lowerRecurrence (5, 0)

/-- LDL pivot recurrence at scalar coordinate 11, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence11 : type_of% (pivotRecurrence (5, 1)) := pivotRecurrence (5, 1)

/-- LDL lower-column recurrence at scalar coordinate 11 for rows of strictly greater rank. -/
theorem lower_column_recurrence11 : type_of% (lowerRecurrence (5, 1)) := lowerRecurrence (5, 1)

/-- LDL pivot recurrence at scalar coordinate 12, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence12 : type_of% (pivotRecurrence (6, 0)) := pivotRecurrence (6, 0)

/-- LDL lower-column recurrence at scalar coordinate 12 for rows of strictly greater rank. -/
theorem lower_column_recurrence12 : type_of% (lowerRecurrence (6, 0)) := lowerRecurrence (6, 0)

/-- LDL pivot recurrence at scalar coordinate 13, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence13 : type_of% (pivotRecurrence (6, 1)) := pivotRecurrence (6, 1)

/-- LDL lower-column recurrence at scalar coordinate 13 for rows of strictly greater rank. -/
theorem lower_column_recurrence13 : type_of% (lowerRecurrence (6, 1)) := lowerRecurrence (6, 1)

/-- LDL pivot recurrence at scalar coordinate 14, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence14 : type_of% (pivotRecurrence (7, 0)) := pivotRecurrence (7, 0)

/-- LDL lower-column recurrence at scalar coordinate 14 for rows of strictly greater rank. -/
theorem lower_column_recurrence14 : type_of% (lowerRecurrence (7, 0)) := lowerRecurrence (7, 0)

/-- LDL pivot recurrence at scalar coordinate 15, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence15 : type_of% (pivotRecurrence (7, 1)) := pivotRecurrence (7, 1)

/-- LDL lower-column recurrence at scalar coordinate 15 for rows of strictly greater rank. -/
theorem lower_column_recurrence15 : type_of% (lowerRecurrence (7, 1)) := lowerRecurrence (7, 1)

/-- LDL pivot recurrence at scalar coordinate 16, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence16 : type_of% (pivotRecurrence (8, 0)) := pivotRecurrence (8, 0)

/-- LDL lower-column recurrence at scalar coordinate 16 for rows of strictly greater rank. -/
theorem lower_column_recurrence16 : type_of% (lowerRecurrence (8, 0)) := lowerRecurrence (8, 0)

/-- LDL pivot recurrence at scalar coordinate 17, subtracting the squared lower entries
weighted by their earlier pivots from the diagonal entry. -/
theorem pivot_recurrence17 : type_of% (pivotRecurrence (8, 1)) := pivotRecurrence (8, 1)

/-- LDL lower-column recurrence at scalar coordinate 17 for rows of strictly greater rank. -/
theorem lower_column_recurrence17 : type_of% (lowerRecurrence (8, 1)) := lowerRecurrence (8, 1)

/-- Every computed rational LDL pivot of the lower-endpoint candidate matrix is strictly
greater than `1 / 10000000`. -/
theorem candidate_positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD _
    pivotRecurrence lowerRecurrence ?_
  decide +kernel

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower
