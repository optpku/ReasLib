module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalComputation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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
