/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperDescentEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperDescentMatrixEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Positive LDL pivots for upper-endpoint descent blocks

For each of the four upper endpoints, exact rational tables satisfy the
unpivoted LDL recurrences for the descent candidate. The diagonal recurrence
subtracts contributions from earlier columns, and the strict lower recurrence
divides the corrected entry by the corresponding diagonal pivot. Every pivot
exceeds `1 / 10000000`.
-/

public section

open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 6400000

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Descent

private theorem finThreeMkTwo (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

/-- Each diagonal pivot in the upper-endpoint descent table is the corresponding matrix
diagonal entry minus the sum of squared lower entries weighted by earlier pivots. -/
theorem pivotRecurrence (i : Fin 3 × Fin 2) :
    candidateD i = candidateK i i - ∑ r : Fin 3 × Fin 2,
      if coordinateRank r < coordinateRank i then
        candidateL i r ^ 2 * candidateD r else 0 := by
  fin_cases i <;> norm_num [finThreeMkTwo, coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- When the row has strictly higher rank than the column, the lower-table entry is the
matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence (i j : Fin 3 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 3 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  fin_cases i <;> fin_cases j <;> norm_num [coordinateRank] at h
  all_goals norm_num [finThreeMkTwo, coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Every computed rational LDL pivot of the upper-endpoint descent matrix for the
memory-two ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
    pivotRecurrence lowerRecurrence ?_
  intro i
  fin_cases i <;> norm_num [finThreeMkTwo]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Descent

private theorem finSevenMkTwo (h : 2 < 7) : (⟨2, h⟩ : Fin 7) = 2 := rfl
private theorem finSevenMkThree (h : 3 < 7) : (⟨3, h⟩ : Fin 7) = 3 := rfl
private theorem finSevenMkFour (h : 4 < 7) : (⟨4, h⟩ : Fin 7) = 4 := rfl
private theorem finSevenMkFive (h : 5 < 7) : (⟨5, h⟩ : Fin 7) = 5 := rfl
private theorem finSevenMkSix (h : 6 < 7) : (⟨6, h⟩ : Fin 7) = 6 := rfl

/-- Each diagonal pivot in the memory-six upper-endpoint descent table is the corresponding
matrix diagonal entry minus the sum of squared lower entries weighted by earlier pivots. -/
theorem pivotRecurrence (i : Fin 7 × Fin 2) :
    candidateD i = candidateK i i - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank i then
        candidateL i r ^ 2 * candidateD r else 0 := by
  fin_cases i <;> simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  all_goals norm_num [finSevenMkTwo, finSevenMkThree, finSevenMkFour, finSevenMkFive,
    finSevenMkSix, coordinateRank]

/-- For a row strictly later than the column in the memory-six upper-endpoint descent table,
the lower entry is the matrix entry minus the contributions of earlier pivots, divided by
the column pivot. -/
theorem lowerRecurrence (i j : Fin 7 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  fin_cases i <;> fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [finSevenMkTwo, finSevenMkThree, finSevenMkFour, finSevenMkFive,
      finSevenMkSix, coordinateRank]

/-- Every computed rational LDL pivot of the memory-six upper-endpoint ADMM descent matrix
strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
    pivotRecurrence lowerRecurrence ?_
  intro i
  fin_cases i <;> norm_num [finSevenMkTwo, finSevenMkThree, finSevenMkFour, finSevenMkFive,
    finSevenMkSix]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Descent

/-- Each diagonal pivot for the memory-eight ADMM descent matrix at parameter `47 / 25` equals
the matrix diagonal entry minus the sum of squared lower entries weighted by pivots at
strictly earlier ranks. -/
theorem pivotRecurrence (i : Fin 9 × Fin 2) :
    candidateD i = candidateK i i - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank i then
        candidateL i r ^ 2 * candidateD r else 0 := by
  fin_cases i <;> simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  all_goals norm_num [coordinateRank]

/-- For a row strictly later than the column in the memory-eight ADMM descent matrix at
parameter `47 / 25`, the lower factor entry equals the matrix entry minus the sum of
products of row and column lower entries weighted by strictly earlier pivots, divided by
the column pivot. -/
theorem lowerRecurrence (i j : Fin 9 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  fin_cases i <;> fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- Every computed rational LDL pivot of the memory-eight ADMM descent matrix at parameter
`47 / 25` strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
    pivotRecurrence lowerRecurrence ?_
  intro i
  fin_cases i <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.Descent

/-- Each diagonal pivot in the memory-eight upper-endpoint ADMM descent table equals
the matrix diagonal entry minus the sum of squared lower entries weighted by pivots at
strictly earlier ranks. -/
theorem pivotRecurrence (i : Fin 9 × Fin 2) :
    candidateD i = candidateK i i - ∑ r : Fin 9 × Fin 2,
      if coordinateRank r < coordinateRank i then
        candidateL i r ^ 2 * candidateD r else 0 := by
  fin_cases i <;> simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  all_goals norm_num [coordinateRank]

/-- For a row of strictly higher rank than the column in the memory-eight upper-endpoint
ADMM descent table, the lower entry equals the matrix entry minus the contributions of
earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence (i j : Fin 9 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 9 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  fin_cases i <;> fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- Every computed rational LDL pivot of the memory-eight upper-endpoint ADMM descent
matrix strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
    pivotRecurrence lowerRecurrence ?_
  intro i
  fin_cases i <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.Descent
