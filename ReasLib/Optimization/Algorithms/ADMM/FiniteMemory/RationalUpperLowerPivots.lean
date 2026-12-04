/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalComputation
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixArithmetic
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateStorage
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalInterpolationWeights
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMoments
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificatePivots
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerPivots
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Lower storage bounds at the upper endpoints

For each of the four upper endpoints, the reconstructed matrix for the
lower storage bound agrees with a rational candidate. This module
checks the LDL recurrences for the memory-two and memory-six candidates
and establishes the pivot bound `1 / 10000000` for all four reconstructed
matrices.
-/

public section

open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 6400000

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Lower

/-- Each diagonal pivot in the upper-endpoint lower certificate is the corresponding matrix
diagonal entry minus the sum of squared lower entries weighted by earlier pivots. -/
theorem pivotRecurrence (i : Fin 3 × Fin 2) :
    candidateD i = candidateK i i - ∑ r : Fin 3 × Fin 2,
      if coordinateRank r < coordinateRank i then
        candidateL i r ^ 2 * candidateD r else 0 := by
  fin_cases i <;> norm_num [
    _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
    coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- When the row has strictly higher rank than the column, the lower-table entry is the
matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence (i j : Fin 3 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 3 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  fin_cases i <;> fin_cases j <;> norm_num [coordinateRank] at h
  all_goals norm_num [
    _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2,
    coordinateRank, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Every computed rational LDL pivot of the upper-endpoint lower certificate matrix for the
memory-two ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
    pivotRecurrence lowerRecurrence ?_
  intro i
  fin_cases i <;> norm_num [
    _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower.finMk3_2]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The reconstructed lower matrix at the upper endpoint of the memory-two rational ADMM
certificate equals the exact matrix used in its LDL recurrence. -/
theorem lowerMatrix_eq :
    lowerMatrix caseOne .upper = CaseOne.Upper.Lower.candidateK := by
  rw [← Computation.lowerTable_eq]
  ext i j
  rcases i with ⟨iBlock, iCoord⟩
  rcases j with ⟨jBlock, jCoord⟩
  fin_cases iBlock <;> fin_cases iCoord <;> fin_cases jBlock <;> fin_cases jCoord <;>
    decide +kernel

/-- Every exact unpivoted LDL pivot of the reconstructed lower matrix at the upper endpoint
of the memory-two rational ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem lowerPositive : PositivePivots (1 / 10000000) (lowerMatrix caseOne .upper) := by
  rw [lowerMatrix_eq]
  exact CaseOne.Upper.Lower.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

open MatrixAssembly

set_option maxHeartbeats 16000000 in
/-- At the upper endpoint `47 / 25` of the memory-eight rational ADMM certificate, the
reconstructed lower matrix equals the exact matrix used in the LDL recurrence. -/
theorem lowerMatrix_eq :
    lowerMatrix caseThree .upper = CaseThree.Upper.Lower.candidateK := by
  ext i j
  rw [lowerMatrix_factored, storage_eq]
  simp_rw [caseThree_reconstructMu_eq_upper_literal]
  rw [interpolation_gap_factored]
  simp_rw [caseThreeUpper_interpolationMoment_eq_literal]
  exact lowerEntry_eq_candidate i j

/-- Every exact unpivoted LDL pivot of the reconstructed lower matrix at the upper endpoint
`47 / 25` of the memory-eight rational ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem lowerPositive : PositivePivots (1 / 10000000) (lowerMatrix caseThree .upper) := by
  rw [lowerMatrix_eq]
  exact ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Lower.candidatePositive

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

open MatrixAssembly

set_option maxHeartbeats 16000000 in
/-- At the upper endpoint `377 / 200` of the memory-eight rational ADMM certificate, the
reconstructed lower matrix equals the exact candidate matrix used in the LDL recurrence. -/
theorem lowerMatrix_eq_candidate : lowerMatrix caseFour .upper = Pilot.candidateK := by
  have hMu (b : Block) (a d : Option (Fin 8)) :
      reconstructMu caseFour b a d = Pilot.literalMu b a d :=
    caseFour_reconstructMu_eq_literal b a d
  ext i j
  rw [lowerMatrix_factored, storage_eq]
  simp_rw [hMu]
  rw [interpolation_gap_factored]
  simp_rw [caseFourUpper_interpolationMoment_eq_literal]
  exact lowerEntry_eq_candidate i j

/-- Every exact unpivoted LDL pivot of the reconstructed lower matrix at the upper endpoint
`377 / 200` of the memory-eight rational ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem lowerPositive : PositivePivots (1 / 10000000) (lowerMatrix caseFour .upper) := by
  rw [lowerMatrix_eq_candidate]
  exact Pilot.candidate_positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Lower

/-- The LDL pivot at scalar coordinate 0, `(0, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence0 :
    candidateD (0, 0) = candidateK (0, 0) (0, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 0) : Fin 7 × Fin 2) then
        candidateL (0, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 0, `(0, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence0 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((0, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (0, 0) =
      (candidateK j (0, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (0, 0) r * candidateD r else 0) / candidateD (0, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 1, `(0, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence1 :
    candidateD (0, 1) = candidateK (0, 1) (0, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((0, 1) : Fin 7 × Fin 2) then
        candidateL (0, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 1, `(0, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence1 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((0, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (0, 1) =
      (candidateK j (0, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((0, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (0, 1) r * candidateD r else 0) / candidateD (0, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 2, `(1, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence2 :
    candidateD (1, 0) = candidateK (1, 0) (1, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 0) : Fin 7 × Fin 2) then
        candidateL (1, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 2, `(1, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence2 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((1, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (1, 0) =
      (candidateK j (1, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (1, 0) r * candidateD r else 0) / candidateD (1, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 3, `(1, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence3 :
    candidateD (1, 1) = candidateK (1, 1) (1, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((1, 1) : Fin 7 × Fin 2) then
        candidateL (1, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 3, `(1, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence3 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((1, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (1, 1) =
      (candidateK j (1, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((1, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (1, 1) r * candidateD r else 0) / candidateD (1, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 4, `(2, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence4 :
    candidateD (2, 0) = candidateK (2, 0) (2, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 0) : Fin 7 × Fin 2) then
        candidateL (2, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 4, `(2, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence4 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((2, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (2, 0) =
      (candidateK j (2, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (2, 0) r * candidateD r else 0) / candidateD (2, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 5, `(2, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence5 :
    candidateD (2, 1) = candidateK (2, 1) (2, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((2, 1) : Fin 7 × Fin 2) then
        candidateL (2, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 5, `(2, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence5 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((2, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (2, 1) =
      (candidateK j (2, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((2, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (2, 1) r * candidateD r else 0) / candidateD (2, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 6, `(3, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence6 :
    candidateD (3, 0) = candidateK (3, 0) (3, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 0) : Fin 7 × Fin 2) then
        candidateL (3, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 6, `(3, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence6 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((3, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (3, 0) =
      (candidateK j (3, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (3, 0) r * candidateD r else 0) / candidateD (3, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 7, `(3, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence7 :
    candidateD (3, 1) = candidateK (3, 1) (3, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((3, 1) : Fin 7 × Fin 2) then
        candidateL (3, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 7, `(3, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence7 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((3, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (3, 1) =
      (candidateK j (3, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((3, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (3, 1) r * candidateD r else 0) / candidateD (3, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 8, `(4, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence8 :
    candidateD (4, 0) = candidateK (4, 0) (4, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 0) : Fin 7 × Fin 2) then
        candidateL (4, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 8, `(4, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence8 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((4, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (4, 0) =
      (candidateK j (4, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (4, 0) r * candidateD r else 0) / candidateD (4, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 9, `(4, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence9 :
    candidateD (4, 1) = candidateK (4, 1) (4, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((4, 1) : Fin 7 × Fin 2) then
        candidateL (4, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 9, `(4, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence9 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((4, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (4, 1) =
      (candidateK j (4, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((4, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (4, 1) r * candidateD r else 0) / candidateD (4, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 10, `(5, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence10 :
    candidateD (5, 0) = candidateK (5, 0) (5, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 0) : Fin 7 × Fin 2) then
        candidateL (5, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 10, `(5, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence10 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((5, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (5, 0) =
      (candidateK j (5, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (5, 0) r * candidateD r else 0) / candidateD (5, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 11, `(5, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence11 :
    candidateD (5, 1) = candidateK (5, 1) (5, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((5, 1) : Fin 7 × Fin 2) then
        candidateL (5, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 11, `(5, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence11 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((5, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (5, 1) =
      (candidateK j (5, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((5, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (5, 1) r * candidateD r else 0) / candidateD (5, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 12, `(6, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence12 :
    candidateD (6, 0) = candidateK (6, 0) (6, 0) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 0) : Fin 7 × Fin 2) then
        candidateL (6, 0) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 12, `(6, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence12 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((6, 0) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (6, 0) =
      (candidateK j (6, 0) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 0) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (6, 0) r * candidateD r else 0) / candidateD (6, 0) := by
  fin_cases j <;> norm_num [coordinateRank] at h
  all_goals
    simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
    norm_num [coordinateRank]

/-- The LDL pivot at scalar coordinate 13, `(6, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence13 :
    candidateD (6, 1) = candidateK (6, 1) (6, 1) - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank ((6, 1) : Fin 7 × Fin 2) then
        candidateL (6, 1) r ^ 2 * candidateD r else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_ofNat]
  norm_num [coordinateRank]

/-- In the column at scalar coordinate 13, `(6, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence13 (j : Fin 7 × Fin 2)
    (h : coordinateRank ((6, 1) : Fin 7 × Fin 2) < coordinateRank j) :
    candidateL j (6, 1) =
      (candidateK j (6, 1) - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank ((6, 1) : Fin 7 × Fin 2) then
          candidateL j r * candidateL (6, 1) r * candidateD r else 0) / candidateD (6, 1) := by
  fin_cases j <;> norm_num [coordinateRank] at h

/-- Every computed rational LDL pivot of the exact lower matrix for memory-six ADMM
at the upper endpoint `187 / 100` strictly exceeds `1 / 10000000`. -/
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
  · intro i
    fin_cases i <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge

open MatrixAssembly

set_option maxHeartbeats 16000000 in
/-- At the upper endpoint `187 / 100` of the memory-six rational ADMM certificate, the
reconstructed lower matrix equals the exact candidate matrix used in the LDL recurrence. -/
theorem lowerMatrix_eq_candidate :
    lowerMatrix caseTwo .upper = CaseTwo.Upper.Lower.candidateK := by
  ext i j
  rw [lowerMatrix_factored, storage_eq]
  simp_rw [caseTwo_reconstructMu_eq_literal]
  rw [interpolation_gap_factored]
  simp_rw [_root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge.interpolationMoment_literalMu]
  exact lowerEntry_eq_candidate i j

/-- Every unpivoted rational LDL pivot of the reconstructed lower matrix for the
memory-six ADMM certificate at `187 / 100` strictly exceeds `1 / 10000000`. -/
theorem lowerPositive : PositivePivots (1 / 10000000) (lowerMatrix caseTwo .upper) := by
  rw [lowerMatrix_eq_candidate]
  exact CaseTwo.Upper.Lower.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge
