/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# LDL pivots for rational lower storage bounds

This module checks the diagonal and lower-column recurrences for the
matrices used to bound the storage quadratic form from below. The checks
give positive pivots with bound `1 / 10000000` at the lower endpoints of
cases one through three and at the upper endpoint of case three.
-/

public section

open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Lower

/-- The pivot at scalar rank 0, coordinate `(0, 0)`, is the diagonal matrix entry
minus the sum of squared lower-factor entries weighted by the preceding pivots. -/
theorem pivotRecurrence0 :
    candidateD (0, 0) = candidateK (0, 0) (0, 0) - ∑ r : Fin 3 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 0) : Fin 3 × Fin 2) then
        candidateL (0, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [
    _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
    coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the column at scalar rank 0, coordinate `(0, 0)`, every row of strictly greater
rank has lower-factor entry equal to the matrix entry minus the contributions of preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence0 (j : Fin 3 × Fin 2)
    (h : coordinateRank ((0, 0) : Fin 3 × Fin 2) < coordinateRank j) :
    candidateL j (0, 0) =
      (candidateK j (0, 0) - ∑ r : Fin 3 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 0) : Fin 3 × Fin 2) then
          candidateL j r * candidateL (0, 0) r * candidateD r else 0) / candidateD (0, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [
        _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
        coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The pivot at scalar rank 1, coordinate `(0, 1)`, is the diagonal matrix entry
minus the sum of squared lower-factor entries weighted by the preceding pivots. -/
theorem pivotRecurrence1 :
    candidateD (0, 1) = candidateK (0, 1) (0, 1) - ∑ r : Fin 3 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 1) : Fin 3 × Fin 2) then
        candidateL (0, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [
    _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
    coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the column at scalar rank 1, coordinate `(0, 1)`, every row of strictly greater
rank has lower-factor entry equal to the matrix entry minus the contributions of preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence1 (j : Fin 3 × Fin 2)
    (h : coordinateRank ((0, 1) : Fin 3 × Fin 2) < coordinateRank j) :
    candidateL j (0, 1) =
      (candidateK j (0, 1) - ∑ r : Fin 3 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 1) : Fin 3 × Fin 2) then
          candidateL j r * candidateL (0, 1) r * candidateD r else 0) / candidateD (0, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [
        _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
        coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The pivot at scalar rank 2, coordinate `(1, 0)`, is the diagonal matrix entry
minus the sum of squared lower-factor entries weighted by the preceding pivots. -/
theorem pivotRecurrence2 :
    candidateD (1, 0) = candidateK (1, 0) (1, 0) - ∑ r : Fin 3 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 0) : Fin 3 × Fin 2) then
        candidateL (1, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [
    _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
    coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the column at scalar rank 2, coordinate `(1, 0)`, every row of strictly greater
rank has lower-factor entry equal to the matrix entry minus the contributions of preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence2 (j : Fin 3 × Fin 2)
    (h : coordinateRank ((1, 0) : Fin 3 × Fin 2) < coordinateRank j) :
    candidateL j (1, 0) =
      (candidateK j (1, 0) - ∑ r : Fin 3 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 0) : Fin 3 × Fin 2) then
          candidateL j r * candidateL (1, 0) r * candidateD r else 0) / candidateD (1, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [
        _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
        coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The pivot at scalar rank 3, coordinate `(1, 1)`, is the diagonal matrix entry
minus the sum of squared lower-factor entries weighted by the preceding pivots. -/
theorem pivotRecurrence3 :
    candidateD (1, 1) = candidateK (1, 1) (1, 1) - ∑ r : Fin 3 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 1) : Fin 3 × Fin 2) then
        candidateL (1, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [
    _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
    coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the column at scalar rank 3, coordinate `(1, 1)`, every row of strictly greater
rank has lower-factor entry equal to the matrix entry minus the contributions of preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence3 (j : Fin 3 × Fin 2)
    (h : coordinateRank ((1, 1) : Fin 3 × Fin 2) < coordinateRank j) :
    candidateL j (1, 1) =
      (candidateK j (1, 1) - ∑ r : Fin 3 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 1) : Fin 3 × Fin 2) then
          candidateL j r * candidateL (1, 1) r * candidateD r else 0) / candidateD (1, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [
        _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
        coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The pivot at scalar rank 4, coordinate `(2, 0)`, is the diagonal matrix entry
minus the sum of squared lower-factor entries weighted by the preceding pivots. -/
theorem pivotRecurrence4 :
    candidateD (2, 0) = candidateK (2, 0) (2, 0) - ∑ r : Fin 3 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 0) : Fin 3 × Fin 2) then
        candidateL (2, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [
    _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
    coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the column at scalar rank 4, coordinate `(2, 0)`, every row of strictly greater
rank has lower-factor entry equal to the matrix entry minus the contributions of preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence4 (j : Fin 3 × Fin 2)
    (h : coordinateRank ((2, 0) : Fin 3 × Fin 2) < coordinateRank j) :
    candidateL j (2, 0) =
      (candidateK j (2, 0) - ∑ r : Fin 3 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 0) : Fin 3 × Fin 2) then
          candidateL j r * candidateL (2, 0) r * candidateD r else 0) / candidateD (2, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [
        _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
        coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The pivot at scalar rank 5, coordinate `(2, 1)`, is the diagonal matrix entry
minus the sum of squared lower-factor entries weighted by the preceding pivots. -/
theorem pivotRecurrence5 :
    candidateD (2, 1) = candidateK (2, 1) (2, 1) - ∑ r : Fin 3 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 1) : Fin 3 × Fin 2) then
        candidateL (2, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [
    _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
    coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the column at scalar rank 5, coordinate `(2, 1)`, every row of strictly greater
rank has lower-factor entry equal to the matrix entry minus the contributions of preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence5 (j : Fin 3 × Fin 2)
    (h : coordinateRank ((2, 1) : Fin 3 × Fin 2) < coordinateRank j) :
    candidateL j (2, 1) =
      (candidateK j (2, 1) - ∑ r : Fin 3 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 1) : Fin 3 × Fin 2) then
          candidateL j r * candidateL (2, 1) r * candidateD r else 0) / candidateD (2, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [
        _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
        coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Every computed LDL pivot of the memory-two rational lower certificate matrix at the lower
endpoint of the parameter interval strictly exceeds `1 / 10000000`. -/
theorem candidatePositive : PositivePivots (1 / 10000000) candidateK := by
  apply positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
  · intro i
    fin_cases i
    · exact pivotRecurrence0
    · exact pivotRecurrence1
    · exact pivotRecurrence2
    · exact pivotRecurrence3
    · exact pivotRecurrence4
    · exact pivotRecurrence5
  · intro i j h
    fin_cases i
    · exact lowerColumnRecurrence0 j h
    · exact lowerColumnRecurrence1 j h
    · exact lowerColumnRecurrence2 j h
    · exact lowerColumnRecurrence3 j h
    · exact lowerColumnRecurrence4 j h
    · exact lowerColumnRecurrence5 j h
  · intro i
    fin_cases i <;> norm_num [
      _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Lower

/-- Each diagonal pivot in the memory-six lower-endpoint table is the matrix diagonal entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence (i : Fin 7 × Fin 2) :
    candidateD i = candidateK i i - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank i then
        candidateL i r ^ 2 * candidateD r else 0 := by
  fin_cases i <;> simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  all_goals norm_num [coordinateRank]

/-- For a row of strictly greater rank than the column, the lower entry is the matrix entry
minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence (i j : Fin 7 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  fin_cases i <;> fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- Every computed rational LDL pivot of the memory-six lower-endpoint ADMM matrix
strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
    pivotRecurrence lowerRecurrence ?_
  intro i
  fin_cases i <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Lower

/-- The LDL pivot at scalar rank 0, coordinate `(0, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence0 :
    candidateD (0, 0) = candidateK (0, 0) (0, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
        candidateL (0, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 0, coordinate `(0, 0)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence0 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 0) =
      (candidateK j (0, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 0) r * candidateD r else 0) / candidateD (0, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 1, coordinate `(0, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence1 :
    candidateD (0, 1) = candidateK (0, 1) (0, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
        candidateL (0, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 1, coordinate `(0, 1)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence1 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 1) =
      (candidateK j (0, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 1) r * candidateD r else 0) / candidateD (0, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 2, coordinate `(1, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence2 :
    candidateD (1, 0) = candidateK (1, 0) (1, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
        candidateL (1, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 2, coordinate `(1, 0)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence2 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 0) =
      (candidateK j (1, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 0) r * candidateD r else 0) / candidateD (1, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 3, coordinate `(1, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence3 :
    candidateD (1, 1) = candidateK (1, 1) (1, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
        candidateL (1, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 3, coordinate `(1, 1)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence3 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 1) =
      (candidateK j (1, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 1) r * candidateD r else 0) / candidateD (1, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 4, coordinate `(2, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence4 :
    candidateD (2, 0) = candidateK (2, 0) (2, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
        candidateL (2, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 4, coordinate `(2, 0)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence4 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 0) =
      (candidateK j (2, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 0) r * candidateD r else 0) / candidateD (2, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 5, coordinate `(2, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence5 :
    candidateD (2, 1) = candidateK (2, 1) (2, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
        candidateL (2, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 5, coordinate `(2, 1)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence5 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 1) =
      (candidateK j (2, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 1) r * candidateD r else 0) / candidateD (2, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 6, coordinate `(3, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence6 :
    candidateD (3, 0) = candidateK (3, 0) (3, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
        candidateL (3, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 6, coordinate `(3, 0)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence6 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 0) =
      (candidateK j (3, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 0) r * candidateD r else 0) / candidateD (3, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 7, coordinate `(3, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence7 :
    candidateD (3, 1) = candidateK (3, 1) (3, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
        candidateL (3, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 7, coordinate `(3, 1)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence7 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 1) =
      (candidateK j (3, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 1) r * candidateD r else 0) / candidateD (3, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 8, coordinate `(4, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence8 :
    candidateD (4, 0) = candidateK (4, 0) (4, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
        candidateL (4, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 8, coordinate `(4, 0)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence8 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 0) =
      (candidateK j (4, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 0) r * candidateD r else 0) / candidateD (4, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 9, coordinate `(4, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence9 :
    candidateD (4, 1) = candidateK (4, 1) (4, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
        candidateL (4, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 9, coordinate `(4, 1)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence9 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 1) =
      (candidateK j (4, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 1) r * candidateD r else 0) / candidateD (4, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 10, coordinate `(5, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence10 :
    candidateD (5, 0) = candidateK (5, 0) (5, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
        candidateL (5, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 10, coordinate `(5, 0)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence10 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 0) =
      (candidateK j (5, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 0) r * candidateD r else 0) / candidateD (5, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 11, coordinate `(5, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence11 :
    candidateD (5, 1) = candidateK (5, 1) (5, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
        candidateL (5, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 11, coordinate `(5, 1)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence11 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 1) =
      (candidateK j (5, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 1) r * candidateD r else 0) / candidateD (5, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 12, coordinate `(6, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence12 :
    candidateD (6, 0) = candidateK (6, 0) (6, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
        candidateL (6, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 12, coordinate `(6, 0)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence12 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 0) =
      (candidateK j (6, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 0) r * candidateD r else 0) / candidateD (6, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 13, coordinate `(6, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence13 :
    candidateD (6, 1) = candidateK (6, 1) (6, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
        candidateL (6, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 13, coordinate `(6, 1)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence13 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 1) =
      (candidateK j (6, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 1) r * candidateD r else 0) / candidateD (6, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 14, coordinate `(7, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence14 :
    candidateD (7, 0) = candidateK (7, 0) (7, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
        candidateL (7, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 14, coordinate `(7, 0)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence14 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 0) =
      (candidateK j (7, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 0) r * candidateD r else 0) / candidateD (7, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 15, coordinate `(7, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence15 :
    candidateD (7, 1) = candidateK (7, 1) (7, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
        candidateL (7, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 15, coordinate `(7, 1)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence15 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 1) =
      (candidateK j (7, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 1) r * candidateD r else 0) / candidateD (7, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 16, coordinate `(8, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence16 :
    candidateD (8, 0) = candidateK (8, 0) (8, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
        candidateL (8, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 16, coordinate `(8, 0)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence16 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 0) =
      (candidateK j (8, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 0) r * candidateD r else 0) / candidateD (8, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 17, coordinate `(8, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence17 :
    candidateD (8, 1) = candidateK (8, 1) (8, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
        candidateL (8, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- At scalar rank 17, coordinate `(8, 1)`, the lower-factor entry in each row of
strictly greater rank equals the matrix entry minus the contributions from preceding
pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence17 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 1) =
      (candidateK j (8, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 1) r * candidateD r else 0) / candidateD (8, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Every computed rational LDL pivot of the memory-eight lower certificate matrix
for ADMM at `187/100` strictly exceeds `1 / 10000000`. -/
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
    · exact lowerColumnRecurrence0 j h
    · exact lowerColumnRecurrence1 j h
    · exact lowerColumnRecurrence2 j h
    · exact lowerColumnRecurrence3 j h
    · exact lowerColumnRecurrence4 j h
    · exact lowerColumnRecurrence5 j h
    · exact lowerColumnRecurrence6 j h
    · exact lowerColumnRecurrence7 j h
    · exact lowerColumnRecurrence8 j h
    · exact lowerColumnRecurrence9 j h
    · exact lowerColumnRecurrence10 j h
    · exact lowerColumnRecurrence11 j h
    · exact lowerColumnRecurrence12 j h
    · exact lowerColumnRecurrence13 j h
    · exact lowerColumnRecurrence14 j h
    · exact lowerColumnRecurrence15 j h
    · exact lowerColumnRecurrence16 j h
    · exact lowerColumnRecurrence17 j h
  · intro i
    fin_cases i <;> norm_num [coordinateRank]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Lower

/-- The LDL pivot at scalar rank 0, coordinate `(0, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence0 :
    candidateD (0, 0) = candidateK (0, 0) (0, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
        candidateL (0, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 0, coordinate `(0, 0)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence0 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 0) =
      (candidateK j (0, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 0) r * candidateD r else 0) / candidateD (0, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 1, coordinate `(0, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence1 :
    candidateD (0, 1) = candidateK (0, 1) (0, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
        candidateL (0, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 1, coordinate `(0, 1)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence1 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((0, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (0, 1) =
      (candidateK j (0, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (0, 1) r * candidateD r else 0) / candidateD (0, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 2, coordinate `(1, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence2 :
    candidateD (1, 0) = candidateK (1, 0) (1, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
        candidateL (1, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 2, coordinate `(1, 0)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence2 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 0) =
      (candidateK j (1, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 0) r * candidateD r else 0) / candidateD (1, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 3, coordinate `(1, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence3 :
    candidateD (1, 1) = candidateK (1, 1) (1, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
        candidateL (1, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 3, coordinate `(1, 1)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence3 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((1, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (1, 1) =
      (candidateK j (1, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (1, 1) r * candidateD r else 0) / candidateD (1, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 4, coordinate `(2, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence4 :
    candidateD (2, 0) = candidateK (2, 0) (2, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
        candidateL (2, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 4, coordinate `(2, 0)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence4 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 0) =
      (candidateK j (2, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 0) r * candidateD r else 0) / candidateD (2, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 5, coordinate `(2, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence5 :
    candidateD (2, 1) = candidateK (2, 1) (2, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
        candidateL (2, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 5, coordinate `(2, 1)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence5 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((2, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (2, 1) =
      (candidateK j (2, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (2, 1) r * candidateD r else 0) / candidateD (2, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 6, coordinate `(3, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence6 :
    candidateD (3, 0) = candidateK (3, 0) (3, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
        candidateL (3, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 6, coordinate `(3, 0)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence6 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 0) =
      (candidateK j (3, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 0) r * candidateD r else 0) / candidateD (3, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 7, coordinate `(3, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence7 :
    candidateD (3, 1) = candidateK (3, 1) (3, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
        candidateL (3, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 7, coordinate `(3, 1)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence7 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((3, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (3, 1) =
      (candidateK j (3, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (3, 1) r * candidateD r else 0) / candidateD (3, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 8, coordinate `(4, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence8 :
    candidateD (4, 0) = candidateK (4, 0) (4, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
        candidateL (4, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 8, coordinate `(4, 0)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence8 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 0) =
      (candidateK j (4, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 0) r * candidateD r else 0) / candidateD (4, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 9, coordinate `(4, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence9 :
    candidateD (4, 1) = candidateK (4, 1) (4, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
        candidateL (4, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 9, coordinate `(4, 1)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence9 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((4, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (4, 1) =
      (candidateK j (4, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (4, 1) r * candidateD r else 0) / candidateD (4, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 10, coordinate `(5, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence10 :
    candidateD (5, 0) = candidateK (5, 0) (5, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
        candidateL (5, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 10, coordinate `(5, 0)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence10 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 0) =
      (candidateK j (5, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 0) r * candidateD r else 0) / candidateD (5, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 11, coordinate `(5, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence11 :
    candidateD (5, 1) = candidateK (5, 1) (5, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
        candidateL (5, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 11, coordinate `(5, 1)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence11 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((5, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (5, 1) =
      (candidateK j (5, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (5, 1) r * candidateD r else 0) / candidateD (5, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 12, coordinate `(6, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence12 :
    candidateD (6, 0) = candidateK (6, 0) (6, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
        candidateL (6, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 12, coordinate `(6, 0)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence12 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 0) =
      (candidateK j (6, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 0) r * candidateD r else 0) / candidateD (6, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 13, coordinate `(6, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence13 :
    candidateD (6, 1) = candidateK (6, 1) (6, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
        candidateL (6, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 13, coordinate `(6, 1)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence13 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((6, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (6, 1) =
      (candidateK j (6, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (6, 1) r * candidateD r else 0) / candidateD (6, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 14, coordinate `(7, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence14 :
    candidateD (7, 0) = candidateK (7, 0) (7, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
        candidateL (7, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 14, coordinate `(7, 0)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence14 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 0) =
      (candidateK j (7, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 0) r * candidateD r else 0) / candidateD (7, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 15, coordinate `(7, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence15 :
    candidateD (7, 1) = candidateK (7, 1) (7, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
        candidateL (7, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 15, coordinate `(7, 1)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence15 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((7, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (7, 1) =
      (candidateK j (7, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((7, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (7, 1) r * candidateD r else 0) / candidateD (7, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 16, coordinate `(8, 0)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence16 :
    candidateD (8, 0) = candidateK (8, 0) (8, 0) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
        candidateL (8, 0) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 16, coordinate `(8, 0)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence16 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 0) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 0) =
      (candidateK j (8, 0) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 0) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 0) r * candidateD r else 0) / candidateD (8, 0) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The LDL pivot at scalar rank 17, coordinate `(8, 1)`, equals the diagonal
matrix entry minus the sum of squared lower-factor entries weighted by pivots
at strictly earlier ranks. -/
theorem pivotRecurrence17 :
    candidateD (8, 1) = candidateK (8, 1) (8, 1) - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
        candidateL (8, 1) r ^ 2 * candidateD r else 0 := by
  norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- In the LDL column at scalar rank 17, coordinate `(8, 1)`, each row of strictly
greater rank has lower-factor entry equal to the matrix entry minus the contributions
from preceding pivots, divided by the pivot of this column. -/
theorem lowerColumnRecurrence17 (j : Fin 9 × Fin 2)
    (h : coordinateRank ((8, 1) : Fin 9 × Fin 2) < coordinateRank j) :
    candidateL j (8, 1) =
      (candidateK j (8, 1) - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank ((8, 1) : Fin 9 × Fin 2) then
          candidateL j r * candidateL (8, 1) r * candidateD r else 0) / candidateD (8, 1) := by
  fin_cases j <;>
    first
    | (exfalso; simpa [coordinateRank] using h)
    | norm_num [coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Every computed rational LDL pivot of the memory-eight lower certificate matrix
for ADMM at `47/25` strictly exceeds `1 / 10000000`. -/
theorem candidatePositive : PositivePivots (1 / 10000000) candidateK := by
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
    · exact lowerColumnRecurrence0 j h
    · exact lowerColumnRecurrence1 j h
    · exact lowerColumnRecurrence2 j h
    · exact lowerColumnRecurrence3 j h
    · exact lowerColumnRecurrence4 j h
    · exact lowerColumnRecurrence5 j h
    · exact lowerColumnRecurrence6 j h
    · exact lowerColumnRecurrence7 j h
    · exact lowerColumnRecurrence8 j h
    · exact lowerColumnRecurrence9 j h
    · exact lowerColumnRecurrence10 j h
    · exact lowerColumnRecurrence11 j h
    · exact lowerColumnRecurrence12 j h
    · exact lowerColumnRecurrence13 j h
    · exact lowerColumnRecurrence14 j h
    · exact lowerColumnRecurrence15 j h
    · exact lowerColumnRecurrence16 j h
    · exact lowerColumnRecurrence17 j h
  · intro i
    fin_cases i <;> norm_num [coordinateRank]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Lower
