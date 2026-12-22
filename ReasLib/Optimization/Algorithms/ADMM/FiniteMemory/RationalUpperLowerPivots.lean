/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.DecideEntries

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
  revert i
  decide +kernel

/-- When the row has strictly higher rank than the column, the lower-table entry is the
matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence (i j : Fin 3 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 3 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  revert i j h
  decide +kernel

/-- Every computed rational LDL pivot of the upper-endpoint lower certificate matrix for the
memory-two ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD (1 / 10000000)
    pivotRecurrence lowerRecurrence ?_
  decide +kernel

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The reconstructed lower matrix at the upper endpoint of the memory-two rational ADMM
certificate equals the exact matrix used in its LDL recurrence. -/
theorem lowerMatrix_eq :
    lowerMatrix caseOne .upper = CaseOne.Upper.Lower.candidateK := by
  rw [← Computation.lowerTable_eq]
  apply Matrix.ext
  admm_decide_entries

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
  simp_rw [caseThree_reconstructMu_eq_literal]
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
      reconstructMu caseFour b a d = RationalCertificates.CaseFour.InterpolationWeights.literalMu b a d :=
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

/-- Each diagonal pivot in the upper-endpoint lower certificate is the corresponding matrix
diagonal entry minus the sum of squared lower entries weighted by earlier pivots. -/
theorem pivotRecurrence (i : Fin 7 × Fin 2) :
    candidateD i = candidateK i i - ∑ r : Fin 7 × Fin 2,
      if coordinateRank r < coordinateRank i then
        candidateL i r ^ 2 * candidateD r else 0 := by
  revert i
  decide +kernel

/-- When the row has strictly higher rank than the column, the lower-table entry is the
matrix entry minus the contributions of earlier pivots, divided by the column pivot. -/
theorem lowerRecurrence (i j : Fin 7 × Fin 2) (h : coordinateRank i < coordinateRank j) :
    candidateL j i =
      (candidateK j i - ∑ r : Fin 7 × Fin 2,
        if coordinateRank r < coordinateRank i then
          candidateL j r * candidateL i r * candidateD r else 0) / candidateD i := by
  revert i j h
  decide +kernel

/-- The LDL pivot at scalar coordinate 0, `(0, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence0 : type_of% (pivotRecurrence (0, 0)) := pivotRecurrence (0, 0)

/-- In the column at scalar coordinate 0, `(0, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence0 : type_of% (lowerRecurrence (0, 0)) := lowerRecurrence (0, 0)

/-- The LDL pivot at scalar coordinate 1, `(0, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence1 : type_of% (pivotRecurrence (0, 1)) := pivotRecurrence (0, 1)

/-- In the column at scalar coordinate 1, `(0, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence1 : type_of% (lowerRecurrence (0, 1)) := lowerRecurrence (0, 1)

/-- The LDL pivot at scalar coordinate 2, `(1, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence2 : type_of% (pivotRecurrence (1, 0)) := pivotRecurrence (1, 0)

/-- In the column at scalar coordinate 2, `(1, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence2 : type_of% (lowerRecurrence (1, 0)) := lowerRecurrence (1, 0)

/-- The LDL pivot at scalar coordinate 3, `(1, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence3 : type_of% (pivotRecurrence (1, 1)) := pivotRecurrence (1, 1)

/-- In the column at scalar coordinate 3, `(1, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence3 : type_of% (lowerRecurrence (1, 1)) := lowerRecurrence (1, 1)

/-- The LDL pivot at scalar coordinate 4, `(2, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence4 : type_of% (pivotRecurrence (2, 0)) := pivotRecurrence (2, 0)

/-- In the column at scalar coordinate 4, `(2, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence4 : type_of% (lowerRecurrence (2, 0)) := lowerRecurrence (2, 0)

/-- The LDL pivot at scalar coordinate 5, `(2, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence5 : type_of% (pivotRecurrence (2, 1)) := pivotRecurrence (2, 1)

/-- In the column at scalar coordinate 5, `(2, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence5 : type_of% (lowerRecurrence (2, 1)) := lowerRecurrence (2, 1)

/-- The LDL pivot at scalar coordinate 6, `(3, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence6 : type_of% (pivotRecurrence (3, 0)) := pivotRecurrence (3, 0)

/-- In the column at scalar coordinate 6, `(3, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence6 : type_of% (lowerRecurrence (3, 0)) := lowerRecurrence (3, 0)

/-- The LDL pivot at scalar coordinate 7, `(3, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence7 : type_of% (pivotRecurrence (3, 1)) := pivotRecurrence (3, 1)

/-- In the column at scalar coordinate 7, `(3, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence7 : type_of% (lowerRecurrence (3, 1)) := lowerRecurrence (3, 1)

/-- The LDL pivot at scalar coordinate 8, `(4, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence8 : type_of% (pivotRecurrence (4, 0)) := pivotRecurrence (4, 0)

/-- In the column at scalar coordinate 8, `(4, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence8 : type_of% (lowerRecurrence (4, 0)) := lowerRecurrence (4, 0)

/-- The LDL pivot at scalar coordinate 9, `(4, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence9 : type_of% (pivotRecurrence (4, 1)) := pivotRecurrence (4, 1)

/-- In the column at scalar coordinate 9, `(4, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence9 : type_of% (lowerRecurrence (4, 1)) := lowerRecurrence (4, 1)

/-- The LDL pivot at scalar coordinate 10, `(5, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence10 : type_of% (pivotRecurrence (5, 0)) := pivotRecurrence (5, 0)

/-- In the column at scalar coordinate 10, `(5, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence10 : type_of% (lowerRecurrence (5, 0)) := lowerRecurrence (5, 0)

/-- The LDL pivot at scalar coordinate 11, `(5, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence11 : type_of% (pivotRecurrence (5, 1)) := pivotRecurrence (5, 1)

/-- In the column at scalar coordinate 11, `(5, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence11 : type_of% (lowerRecurrence (5, 1)) := lowerRecurrence (5, 1)

/-- The LDL pivot at scalar coordinate 12, `(6, 0)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence12 : type_of% (pivotRecurrence (6, 0)) := pivotRecurrence (6, 0)

/-- In the column at scalar coordinate 12, `(6, 0)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence12 : type_of% (lowerRecurrence (6, 0)) := lowerRecurrence (6, 0)

/-- The LDL pivot at scalar coordinate 13, `(6, 1)`, is the diagonal matrix entry
minus the sum of squared lower entries weighted by pivots at strictly earlier ranks. -/
theorem pivotRecurrence13 : type_of% (pivotRecurrence (6, 1)) := pivotRecurrence (6, 1)

/-- In the column at scalar coordinate 13, `(6, 1)`, each row of strictly greater
rank has lower entry equal to the matrix entry minus the contributions of earlier pivots,
divided by the column pivot. -/
theorem lowerColumnRecurrence13 : type_of% (lowerRecurrence (6, 1)) := lowerRecurrence (6, 1)

/-- Every computed rational LDL pivot of the exact lower matrix for memory-six ADMM
at the upper endpoint `187 / 100` strictly exceeds `1 / 10000000`. -/
theorem positivePivots : PositivePivots (1 / 10000000) candidateK := by
  refine positivePivots_of_recurrences candidateK candidateL candidateD _
    pivotRecurrence lowerRecurrence ?_
  decide +kernel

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
