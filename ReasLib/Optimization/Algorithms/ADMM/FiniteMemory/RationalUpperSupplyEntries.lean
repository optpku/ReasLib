/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

/-! Exact rational supply entries at the upper endpoint of the memory-two ADMM certificate. -/

public section

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

open MatrixAssembly

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 0)` and column `(0, 0)`. -/
theorem supply_0_0 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 0) (0, 0) =
      literalQ (0, 0) (0, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 0)` and column `(0, 1)`. -/
theorem supply_0_1 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 0) (0, 1) =
      literalQ (0, 0) (0, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 0)` and column `(1, 0)`. -/
theorem supply_0_2 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 0) (1, 0) =
      literalQ (0, 0) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 0)` and column `(1, 1)`. -/
theorem supply_0_3 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 0) (1, 1) =
      literalQ (0, 0) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 0)` and column `(2, 0)`. -/
theorem supply_0_4 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 0) (2, 0) =
      literalQ (0, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 0)` and column `(2, 1)`. -/
theorem supply_0_5 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 0) (2, 1) =
      literalQ (0, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 0)` and column `(3, 0)`. -/
theorem supply_0_6 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 0) (3, 0) =
      literalQ (0, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 0)` and column `(3, 1)`. -/
theorem supply_0_7 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 0) (3, 1) =
      literalQ (0, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, row `(0, 0)`
of the rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_0 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 0) j =
      literalQ (0, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_0_0
  · exact supply_0_1
  · exact supply_0_2
  · exact supply_0_3
  · exact supply_0_4
  · exact supply_0_5
  · exact supply_0_6
  · exact supply_0_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 1)` and column `(0, 0)`. -/
theorem supply_1_0 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 1) (0, 0) =
      literalQ (0, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_1, lookup_literalQ_1_0] using supply_0_1

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 1)` and column `(0, 1)`. -/
theorem supply_1_1 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 1) (0, 1) =
      literalQ (0, 1) (0, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 1)` and column `(1, 0)`. -/
theorem supply_1_2 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 1) (1, 0) =
      literalQ (0, 1) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 1)` and column `(1, 1)`. -/
theorem supply_1_3 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 1) (1, 1) =
      literalQ (0, 1) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 1)` and column `(2, 0)`. -/
theorem supply_1_4 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 1) (2, 0) =
      literalQ (0, 1) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 1)` and column `(2, 1)`. -/
theorem supply_1_5 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 1) (2, 1) =
      literalQ (0, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 1)` and column `(3, 0)`. -/
theorem supply_1_6 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 1) (3, 0) =
      literalQ (0, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(0, 1)` and column `(3, 1)`. -/
theorem supply_1_7 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 1) (3, 1) =
      literalQ (0, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, row `(0, 1)`
of the rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_1 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 1) j =
      literalQ (0, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_1_0
  · exact supply_1_1
  · exact supply_1_2
  · exact supply_1_3
  · exact supply_1_4
  · exact supply_1_5
  · exact supply_1_6
  · exact supply_1_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 0)` and column `(0, 0)`. -/
theorem supply_2_0 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 0) (0, 0) =
      literalQ (1, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_2, lookup_literalQ_2_0] using supply_0_2

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 0)` and column `(0, 1)`. -/
theorem supply_2_1 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 0) (0, 1) =
      literalQ (1, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_2, lookup_literalQ_2_1] using supply_1_2

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 0)` and column `(1, 0)`. -/
theorem supply_2_2 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 0) (1, 0) =
      literalQ (1, 0) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 0)` and column `(1, 1)`. -/
theorem supply_2_3 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 0) (1, 1) =
      literalQ (1, 0) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 0)` and column `(2, 0)`. -/
theorem supply_2_4 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 0) (2, 0) =
      literalQ (1, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 0)` and column `(2, 1)`. -/
theorem supply_2_5 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 0) (2, 1) =
      literalQ (1, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 0)` and column `(3, 0)`. -/
theorem supply_2_6 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 0) (3, 0) =
      literalQ (1, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 0)` and column `(3, 1)`. -/
theorem supply_2_7 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 0) (3, 1) =
      literalQ (1, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, row `(1, 0)`
of the rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_2 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 0) j =
      literalQ (1, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_2_0
  · exact supply_2_1
  · exact supply_2_2
  · exact supply_2_3
  · exact supply_2_4
  · exact supply_2_5
  · exact supply_2_6
  · exact supply_2_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 1)` and column `(0, 0)`. -/
theorem supply_3_0 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 1) (0, 0) =
      literalQ (1, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_3, lookup_literalQ_3_0] using supply_0_3

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 1)` and column `(0, 1)`. -/
theorem supply_3_1 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 1) (0, 1) =
      literalQ (1, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_3, lookup_literalQ_3_1] using supply_1_3

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 1)` and column `(1, 0)`. -/
theorem supply_3_2 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 1) (1, 0) =
      literalQ (1, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_3, lookup_literalQ_3_2] using supply_2_3

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 1)` and column `(1, 1)`. -/
theorem supply_3_3 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 1) (1, 1) =
      literalQ (1, 1) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 1)` and column `(2, 0)`. -/
theorem supply_3_4 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 1) (2, 0) =
      literalQ (1, 1) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 1)` and column `(2, 1)`. -/
theorem supply_3_5 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 1) (2, 1) =
      literalQ (1, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 1)` and column `(3, 0)`. -/
theorem supply_3_6 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 1) (3, 0) =
      literalQ (1, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(1, 1)` and column `(3, 1)`. -/
theorem supply_3_7 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 1) (3, 1) =
      literalQ (1, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, row `(1, 1)`
of the rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_3 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 1) j =
      literalQ (1, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_3_0
  · exact supply_3_1
  · exact supply_3_2
  · exact supply_3_3
  · exact supply_3_4
  · exact supply_3_5
  · exact supply_3_6
  · exact supply_3_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 0)` and column `(0, 0)`. -/
theorem supply_4_0 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 0) (0, 0) =
      literalQ (2, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_4, lookup_literalQ_4_0] using supply_0_4

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 0)` and column `(0, 1)`. -/
theorem supply_4_1 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 0) (0, 1) =
      literalQ (2, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_4, lookup_literalQ_4_1] using supply_1_4

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 0)` and column `(1, 0)`. -/
theorem supply_4_2 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 0) (1, 0) =
      literalQ (2, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_4, lookup_literalQ_4_2] using supply_2_4

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 0)` and column `(1, 1)`. -/
theorem supply_4_3 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 0) (1, 1) =
      literalQ (2, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_4, lookup_literalQ_4_3] using supply_3_4

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 0)` and column `(2, 0)`. -/
theorem supply_4_4 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 0) (2, 0) =
      literalQ (2, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 0)` and column `(2, 1)`. -/
theorem supply_4_5 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 0) (2, 1) =
      literalQ (2, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 0)` and column `(3, 0)`. -/
theorem supply_4_6 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 0) (3, 0) =
      literalQ (2, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 0)` and column `(3, 1)`. -/
theorem supply_4_7 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 0) (3, 1) =
      literalQ (2, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, row `(2, 0)`
of the rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_4 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 0) j =
      literalQ (2, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_4_0
  · exact supply_4_1
  · exact supply_4_2
  · exact supply_4_3
  · exact supply_4_4
  · exact supply_4_5
  · exact supply_4_6
  · exact supply_4_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 1)` and column `(0, 0)`. -/
theorem supply_5_0 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 1) (0, 0) =
      literalQ (2, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_5, lookup_literalQ_5_0] using supply_0_5

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 1)` and column `(0, 1)`. -/
theorem supply_5_1 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 1) (0, 1) =
      literalQ (2, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_5, lookup_literalQ_5_1] using supply_1_5

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 1)` and column `(1, 0)`. -/
theorem supply_5_2 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 1) (1, 0) =
      literalQ (2, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_5, lookup_literalQ_5_2] using supply_2_5

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 1)` and column `(1, 1)`. -/
theorem supply_5_3 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 1) (1, 1) =
      literalQ (2, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_5, lookup_literalQ_5_3] using supply_3_5

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 1)` and column `(2, 0)`. -/
theorem supply_5_4 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 1) (2, 0) =
      literalQ (2, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_5, lookup_literalQ_5_4] using supply_4_5

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 1)` and column `(2, 1)`. -/
theorem supply_5_5 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 1) (2, 1) =
      literalQ (2, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 1)` and column `(3, 0)`. -/
theorem supply_5_6 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 1) (3, 0) =
      literalQ (2, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(2, 1)` and column `(3, 1)`. -/
theorem supply_5_7 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 1) (3, 1) =
      literalQ (2, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, row `(2, 1)`
of the rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_5 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 1) j =
      literalQ (2, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_5_0
  · exact supply_5_1
  · exact supply_5_2
  · exact supply_5_3
  · exact supply_5_4
  · exact supply_5_5
  · exact supply_5_6
  · exact supply_5_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 0)` and column `(0, 0)`. -/
theorem supply_6_0 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 0) (0, 0) =
      literalQ (3, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_6, lookup_literalQ_6_0] using supply_0_6

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 0)` and column `(0, 1)`. -/
theorem supply_6_1 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 0) (0, 1) =
      literalQ (3, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_6, lookup_literalQ_6_1] using supply_1_6

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 0)` and column `(1, 0)`. -/
theorem supply_6_2 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 0) (1, 0) =
      literalQ (3, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_6, lookup_literalQ_6_2] using supply_2_6

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 0)` and column `(1, 1)`. -/
theorem supply_6_3 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 0) (1, 1) =
      literalQ (3, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_6, lookup_literalQ_6_3] using supply_3_6

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 0)` and column `(2, 0)`. -/
theorem supply_6_4 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 0) (2, 0) =
      literalQ (3, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_6, lookup_literalQ_6_4] using supply_4_6

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 0)` and column `(2, 1)`. -/
theorem supply_6_5 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 0) (2, 1) =
      literalQ (3, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_6, lookup_literalQ_6_5] using supply_5_6

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 0)` and column `(3, 0)`. -/
theorem supply_6_6 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 0) (3, 0) =
      literalQ (3, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 0)` and column `(3, 1)`. -/
theorem supply_6_7 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 0) (3, 1) =
      literalQ (3, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, row `(3, 0)`
of the rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_6 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 0) j =
      literalQ (3, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_6_0
  · exact supply_6_1
  · exact supply_6_2
  · exact supply_6_3
  · exact supply_6_4
  · exact supply_6_5
  · exact supply_6_6
  · exact supply_6_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 1)` and column `(0, 0)`. -/
theorem supply_7_0 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 1) (0, 0) =
      literalQ (3, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_7, lookup_literalQ_7_0] using supply_0_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 1)` and column `(0, 1)`. -/
theorem supply_7_1 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 1) (0, 1) =
      literalQ (3, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_7, lookup_literalQ_7_1] using supply_1_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 1)` and column `(1, 0)`. -/
theorem supply_7_2 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 1) (1, 0) =
      literalQ (3, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_7, lookup_literalQ_7_2] using supply_2_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 1)` and column `(1, 1)`. -/
theorem supply_7_3 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 1) (1, 1) =
      literalQ (3, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_7, lookup_literalQ_7_3] using supply_3_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 1)` and column `(2, 0)`. -/
theorem supply_7_4 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 1) (2, 0) =
      literalQ (3, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_7, lookup_literalQ_7_4] using supply_4_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 1)` and column `(2, 1)`. -/
theorem supply_7_5 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 1) (2, 1) =
      literalQ (3, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_7, lookup_literalQ_7_5] using supply_5_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 1)` and column `(3, 0)`. -/
theorem supply_7_6 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 1) (3, 0) =
      literalQ (3, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_7, lookup_literalQ_7_6] using supply_6_7

/-- At the upper endpoint of the memory-two ADMM certificate, the rational supply
matrix agrees with the literal table at row `(3, 1)` and column `(3, 1)`. -/
theorem supply_7_7 :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 1) (3, 1) =
      literalQ (3, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the upper endpoint of the memory-two ADMM certificate, row `(3, 1)`
of the rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_7 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 1) j =
      literalQ (3, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_7_0
  · exact supply_7_1
  · exact supply_7_2
  · exact supply_7_3
  · exact supply_7_4
  · exact supply_7_5
  · exact supply_7_6
  · exact supply_7_7

/-- Every entry of the exact literal table agrees with the rational matrix reconstructed
from the memory-two ADMM supply quadratic at the upper endpoint `17/10`. -/
theorem supplyMatrix_eq :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) = literalQ := by
  ext ⟨i, a⟩ j
  fin_cases i <;> fin_cases a
  · exact supply_row_0 j
  · exact supply_row_1 j
  · exact supply_row_2 j
  · exact supply_row_3 j
  · exact supply_row_4 j
  · exact supply_row_5 j
  · exact supply_row_6 j
  · exact supply_row_7 j

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge
