/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseFourLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryTwoLowerEntries
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact rational verification of supply matrix entries for finite-memory ADMM
certificates at their lower endpoints by symbolic sparse expansion. -/

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(0, 0)`. -/
theorem supply_0_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (0, 0) =
    literalQ (0, 0) (0, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(0, 1)`. -/
theorem supply_0_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (0, 1) =
    literalQ (0, 0) (0, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(1, 0)`. -/
theorem supply_0_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (1, 0) =
    literalQ (0, 0) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(1, 1)`. -/
theorem supply_0_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (1, 1) =
    literalQ (0, 0) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(2, 0)`. -/
theorem supply_0_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (2, 0) =
    literalQ (0, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(2, 1)`. -/
theorem supply_0_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (2, 1) =
    literalQ (0, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(3, 0)`. -/
theorem supply_0_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (3, 0) =
    literalQ (0, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(3, 1)`. -/
theorem supply_0_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (3, 1) =
    literalQ (0, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(4, 0)`. -/
theorem supply_0_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (4, 0) =
    literalQ (0, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(4, 1)`. -/
theorem supply_0_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (4, 1) =
    literalQ (0, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(5, 0)`. -/
theorem supply_0_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (5, 0) =
    literalQ (0, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(5, 1)`. -/
theorem supply_0_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (5, 1) =
    literalQ (0, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(6, 0)`. -/
theorem supply_0_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (6, 0) =
    literalQ (0, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(6, 1)`. -/
theorem supply_0_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (6, 1) =
    literalQ (0, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(7, 0)`. -/
theorem supply_0_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (7, 0) =
    literalQ (0, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(7, 1)`. -/
theorem supply_0_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (7, 1) =
    literalQ (0, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(8, 0)`. -/
theorem supply_0_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (8, 0) =
    literalQ (0, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(8, 1)`. -/
theorem supply_0_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (8, 1) =
    literalQ (0, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(9, 0)`. -/
theorem supply_0_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (9, 0) =
    literalQ (0, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 0)` and column `(9, 1)`. -/
theorem supply_0_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) (9, 1) =
    literalQ (0, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(0, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_0 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) j =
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
  · exact supply_0_8
  · exact supply_0_9
  · exact supply_0_10
  · exact supply_0_11
  · exact supply_0_12
  · exact supply_0_13
  · exact supply_0_14
  · exact supply_0_15
  · exact supply_0_16
  · exact supply_0_17
  · exact supply_0_18
  · exact supply_0_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(0, 0)`. -/
theorem supply_1_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (0, 0) =
    literalQ (0, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_1, lookup_literalQ_1_0] using supply_0_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(0, 1)`. -/
theorem supply_1_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (0, 1) =
    literalQ (0, 1) (0, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(1, 0)`. -/
theorem supply_1_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (1, 0) =
    literalQ (0, 1) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(1, 1)`. -/
theorem supply_1_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (1, 1) =
    literalQ (0, 1) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(2, 0)`. -/
theorem supply_1_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (2, 0) =
    literalQ (0, 1) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(2, 1)`. -/
theorem supply_1_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (2, 1) =
    literalQ (0, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(3, 0)`. -/
theorem supply_1_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (3, 0) =
    literalQ (0, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(3, 1)`. -/
theorem supply_1_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (3, 1) =
    literalQ (0, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(4, 0)`. -/
theorem supply_1_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (4, 0) =
    literalQ (0, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(4, 1)`. -/
theorem supply_1_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (4, 1) =
    literalQ (0, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(5, 0)`. -/
theorem supply_1_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (5, 0) =
    literalQ (0, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(5, 1)`. -/
theorem supply_1_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (5, 1) =
    literalQ (0, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(6, 0)`. -/
theorem supply_1_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (6, 0) =
    literalQ (0, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(6, 1)`. -/
theorem supply_1_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (6, 1) =
    literalQ (0, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(7, 0)`. -/
theorem supply_1_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (7, 0) =
    literalQ (0, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(7, 1)`. -/
theorem supply_1_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (7, 1) =
    literalQ (0, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(8, 0)`. -/
theorem supply_1_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (8, 0) =
    literalQ (0, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(8, 1)`. -/
theorem supply_1_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (8, 1) =
    literalQ (0, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(9, 0)`. -/
theorem supply_1_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (9, 0) =
    literalQ (0, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(0, 1)` and column `(9, 1)`. -/
theorem supply_1_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) (9, 1) =
    literalQ (0, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(0, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_1 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) j =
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
  · exact supply_1_8
  · exact supply_1_9
  · exact supply_1_10
  · exact supply_1_11
  · exact supply_1_12
  · exact supply_1_13
  · exact supply_1_14
  · exact supply_1_15
  · exact supply_1_16
  · exact supply_1_17
  · exact supply_1_18
  · exact supply_1_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(0, 0)`. -/
theorem supply_2_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (0, 0) =
    literalQ (1, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_2, lookup_literalQ_2_0] using supply_0_2

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(0, 1)`. -/
theorem supply_2_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (0, 1) =
    literalQ (1, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_2, lookup_literalQ_2_1] using supply_1_2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(1, 0)`. -/
theorem supply_2_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (1, 0) =
    literalQ (1, 0) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(1, 1)`. -/
theorem supply_2_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (1, 1) =
    literalQ (1, 0) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(2, 0)`. -/
theorem supply_2_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (2, 0) =
    literalQ (1, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(2, 1)`. -/
theorem supply_2_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (2, 1) =
    literalQ (1, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(3, 0)`. -/
theorem supply_2_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (3, 0) =
    literalQ (1, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(3, 1)`. -/
theorem supply_2_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (3, 1) =
    literalQ (1, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(4, 0)`. -/
theorem supply_2_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (4, 0) =
    literalQ (1, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(4, 1)`. -/
theorem supply_2_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (4, 1) =
    literalQ (1, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(5, 0)`. -/
theorem supply_2_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (5, 0) =
    literalQ (1, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(5, 1)`. -/
theorem supply_2_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (5, 1) =
    literalQ (1, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(6, 0)`. -/
theorem supply_2_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (6, 0) =
    literalQ (1, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(6, 1)`. -/
theorem supply_2_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (6, 1) =
    literalQ (1, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(7, 0)`. -/
theorem supply_2_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (7, 0) =
    literalQ (1, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(7, 1)`. -/
theorem supply_2_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (7, 1) =
    literalQ (1, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(8, 0)`. -/
theorem supply_2_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (8, 0) =
    literalQ (1, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(8, 1)`. -/
theorem supply_2_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (8, 1) =
    literalQ (1, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(9, 0)`. -/
theorem supply_2_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (9, 0) =
    literalQ (1, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 0)` and column `(9, 1)`. -/
theorem supply_2_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) (9, 1) =
    literalQ (1, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(1, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_2 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) j =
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
  · exact supply_2_8
  · exact supply_2_9
  · exact supply_2_10
  · exact supply_2_11
  · exact supply_2_12
  · exact supply_2_13
  · exact supply_2_14
  · exact supply_2_15
  · exact supply_2_16
  · exact supply_2_17
  · exact supply_2_18
  · exact supply_2_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(0, 0)`. -/
theorem supply_3_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (0, 0) =
    literalQ (1, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_3, lookup_literalQ_3_0] using supply_0_3

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(0, 1)`. -/
theorem supply_3_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (0, 1) =
    literalQ (1, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_3, lookup_literalQ_3_1] using supply_1_3

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(1, 0)`. -/
theorem supply_3_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (1, 0) =
    literalQ (1, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_3, lookup_literalQ_3_2] using supply_2_3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(1, 1)`. -/
theorem supply_3_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (1, 1) =
    literalQ (1, 1) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(2, 0)`. -/
theorem supply_3_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (2, 0) =
    literalQ (1, 1) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(2, 1)`. -/
theorem supply_3_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (2, 1) =
    literalQ (1, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(3, 0)`. -/
theorem supply_3_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (3, 0) =
    literalQ (1, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(3, 1)`. -/
theorem supply_3_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (3, 1) =
    literalQ (1, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(4, 0)`. -/
theorem supply_3_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (4, 0) =
    literalQ (1, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(4, 1)`. -/
theorem supply_3_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (4, 1) =
    literalQ (1, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(5, 0)`. -/
theorem supply_3_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (5, 0) =
    literalQ (1, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(5, 1)`. -/
theorem supply_3_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (5, 1) =
    literalQ (1, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(6, 0)`. -/
theorem supply_3_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (6, 0) =
    literalQ (1, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(6, 1)`. -/
theorem supply_3_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (6, 1) =
    literalQ (1, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(7, 0)`. -/
theorem supply_3_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (7, 0) =
    literalQ (1, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(7, 1)`. -/
theorem supply_3_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (7, 1) =
    literalQ (1, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(8, 0)`. -/
theorem supply_3_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (8, 0) =
    literalQ (1, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(8, 1)`. -/
theorem supply_3_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (8, 1) =
    literalQ (1, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(9, 0)`. -/
theorem supply_3_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (9, 0) =
    literalQ (1, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(1, 1)` and column `(9, 1)`. -/
theorem supply_3_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) (9, 1) =
    literalQ (1, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(1, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_3 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) j =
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
  · exact supply_3_8
  · exact supply_3_9
  · exact supply_3_10
  · exact supply_3_11
  · exact supply_3_12
  · exact supply_3_13
  · exact supply_3_14
  · exact supply_3_15
  · exact supply_3_16
  · exact supply_3_17
  · exact supply_3_18
  · exact supply_3_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(0, 0)`. -/
theorem supply_4_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (0, 0) =
    literalQ (2, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_4, lookup_literalQ_4_0] using supply_0_4

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(0, 1)`. -/
theorem supply_4_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (0, 1) =
    literalQ (2, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_4, lookup_literalQ_4_1] using supply_1_4

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(1, 0)`. -/
theorem supply_4_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (1, 0) =
    literalQ (2, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_4, lookup_literalQ_4_2] using supply_2_4

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(1, 1)`. -/
theorem supply_4_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (1, 1) =
    literalQ (2, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_4, lookup_literalQ_4_3] using supply_3_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(2, 0)`. -/
theorem supply_4_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (2, 0) =
    literalQ (2, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(2, 1)`. -/
theorem supply_4_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (2, 1) =
    literalQ (2, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(3, 0)`. -/
theorem supply_4_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (3, 0) =
    literalQ (2, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(3, 1)`. -/
theorem supply_4_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (3, 1) =
    literalQ (2, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(4, 0)`. -/
theorem supply_4_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (4, 0) =
    literalQ (2, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(4, 1)`. -/
theorem supply_4_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (4, 1) =
    literalQ (2, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(5, 0)`. -/
theorem supply_4_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (5, 0) =
    literalQ (2, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(5, 1)`. -/
theorem supply_4_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (5, 1) =
    literalQ (2, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(6, 0)`. -/
theorem supply_4_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (6, 0) =
    literalQ (2, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(6, 1)`. -/
theorem supply_4_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (6, 1) =
    literalQ (2, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(7, 0)`. -/
theorem supply_4_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (7, 0) =
    literalQ (2, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(7, 1)`. -/
theorem supply_4_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (7, 1) =
    literalQ (2, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(8, 0)`. -/
theorem supply_4_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (8, 0) =
    literalQ (2, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(8, 1)`. -/
theorem supply_4_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (8, 1) =
    literalQ (2, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(9, 0)`. -/
theorem supply_4_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (9, 0) =
    literalQ (2, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 0)` and column `(9, 1)`. -/
theorem supply_4_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) (9, 1) =
    literalQ (2, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(2, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_4 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) j =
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
  · exact supply_4_8
  · exact supply_4_9
  · exact supply_4_10
  · exact supply_4_11
  · exact supply_4_12
  · exact supply_4_13
  · exact supply_4_14
  · exact supply_4_15
  · exact supply_4_16
  · exact supply_4_17
  · exact supply_4_18
  · exact supply_4_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(0, 0)`. -/
theorem supply_5_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (0, 0) =
    literalQ (2, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_5, lookup_literalQ_5_0] using supply_0_5

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(0, 1)`. -/
theorem supply_5_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (0, 1) =
    literalQ (2, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_5, lookup_literalQ_5_1] using supply_1_5

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(1, 0)`. -/
theorem supply_5_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (1, 0) =
    literalQ (2, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_5, lookup_literalQ_5_2] using supply_2_5

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(1, 1)`. -/
theorem supply_5_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (1, 1) =
    literalQ (2, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_5, lookup_literalQ_5_3] using supply_3_5

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(2, 0)`. -/
theorem supply_5_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (2, 0) =
    literalQ (2, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_5, lookup_literalQ_5_4] using supply_4_5

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(2, 1)`. -/
theorem supply_5_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (2, 1) =
    literalQ (2, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(3, 0)`. -/
theorem supply_5_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (3, 0) =
    literalQ (2, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(3, 1)`. -/
theorem supply_5_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (3, 1) =
    literalQ (2, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(4, 0)`. -/
theorem supply_5_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (4, 0) =
    literalQ (2, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(4, 1)`. -/
theorem supply_5_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (4, 1) =
    literalQ (2, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(5, 0)`. -/
theorem supply_5_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (5, 0) =
    literalQ (2, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(5, 1)`. -/
theorem supply_5_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (5, 1) =
    literalQ (2, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(6, 0)`. -/
theorem supply_5_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (6, 0) =
    literalQ (2, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(6, 1)`. -/
theorem supply_5_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (6, 1) =
    literalQ (2, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(7, 0)`. -/
theorem supply_5_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (7, 0) =
    literalQ (2, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(7, 1)`. -/
theorem supply_5_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (7, 1) =
    literalQ (2, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(8, 0)`. -/
theorem supply_5_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (8, 0) =
    literalQ (2, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(8, 1)`. -/
theorem supply_5_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (8, 1) =
    literalQ (2, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(9, 0)`. -/
theorem supply_5_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (9, 0) =
    literalQ (2, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(2, 1)` and column `(9, 1)`. -/
theorem supply_5_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) (9, 1) =
    literalQ (2, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(2, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_5 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) j =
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
  · exact supply_5_8
  · exact supply_5_9
  · exact supply_5_10
  · exact supply_5_11
  · exact supply_5_12
  · exact supply_5_13
  · exact supply_5_14
  · exact supply_5_15
  · exact supply_5_16
  · exact supply_5_17
  · exact supply_5_18
  · exact supply_5_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(0, 0)`. -/
theorem supply_6_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (0, 0) =
    literalQ (3, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_6, lookup_literalQ_6_0] using supply_0_6

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(0, 1)`. -/
theorem supply_6_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (0, 1) =
    literalQ (3, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_6, lookup_literalQ_6_1] using supply_1_6

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(1, 0)`. -/
theorem supply_6_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (1, 0) =
    literalQ (3, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_6, lookup_literalQ_6_2] using supply_2_6

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(1, 1)`. -/
theorem supply_6_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (1, 1) =
    literalQ (3, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_6, lookup_literalQ_6_3] using supply_3_6

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(2, 0)`. -/
theorem supply_6_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (2, 0) =
    literalQ (3, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_6, lookup_literalQ_6_4] using supply_4_6

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(2, 1)`. -/
theorem supply_6_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (2, 1) =
    literalQ (3, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_6, lookup_literalQ_6_5] using supply_5_6

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(3, 0)`. -/
theorem supply_6_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (3, 0) =
    literalQ (3, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(3, 1)`. -/
theorem supply_6_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (3, 1) =
    literalQ (3, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(4, 0)`. -/
theorem supply_6_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (4, 0) =
    literalQ (3, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(4, 1)`. -/
theorem supply_6_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (4, 1) =
    literalQ (3, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(5, 0)`. -/
theorem supply_6_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (5, 0) =
    literalQ (3, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(5, 1)`. -/
theorem supply_6_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (5, 1) =
    literalQ (3, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(6, 0)`. -/
theorem supply_6_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (6, 0) =
    literalQ (3, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(6, 1)`. -/
theorem supply_6_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (6, 1) =
    literalQ (3, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(7, 0)`. -/
theorem supply_6_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (7, 0) =
    literalQ (3, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(7, 1)`. -/
theorem supply_6_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (7, 1) =
    literalQ (3, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(8, 0)`. -/
theorem supply_6_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (8, 0) =
    literalQ (3, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(8, 1)`. -/
theorem supply_6_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (8, 1) =
    literalQ (3, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(9, 0)`. -/
theorem supply_6_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (9, 0) =
    literalQ (3, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 0)` and column `(9, 1)`. -/
theorem supply_6_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) (9, 1) =
    literalQ (3, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(3, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_6 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) j =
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
  · exact supply_6_8
  · exact supply_6_9
  · exact supply_6_10
  · exact supply_6_11
  · exact supply_6_12
  · exact supply_6_13
  · exact supply_6_14
  · exact supply_6_15
  · exact supply_6_16
  · exact supply_6_17
  · exact supply_6_18
  · exact supply_6_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(0, 0)`. -/
theorem supply_7_0 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (0, 0) =
      literalQ (3, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_7, lookup_literalQ_7_0] using supply_0_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(0, 1)`. -/
theorem supply_7_1 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (0, 1) =
      literalQ (3, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_7, lookup_literalQ_7_1] using supply_1_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(1, 0)`. -/
theorem supply_7_2 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (1, 0) =
      literalQ (3, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_7, lookup_literalQ_7_2] using supply_2_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(1, 1)`. -/
theorem supply_7_3 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (1, 1) =
      literalQ (3, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_7, lookup_literalQ_7_3] using supply_3_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(2, 0)`. -/
theorem supply_7_4 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (2, 0) =
      literalQ (3, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_7, lookup_literalQ_7_4] using supply_4_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(2, 1)`. -/
theorem supply_7_5 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (2, 1) =
      literalQ (3, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_7, lookup_literalQ_7_5] using supply_5_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(3, 0)`. -/
theorem supply_7_6 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (3, 0) =
      literalQ (3, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_7, lookup_literalQ_7_6] using supply_6_7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(3, 1)`. -/
theorem supply_7_7 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (3, 1) =
      literalQ (3, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(4, 0)`. -/
theorem supply_7_8 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (4, 0) =
      literalQ (3, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(4, 1)`. -/
theorem supply_7_9 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (4, 1) =
      literalQ (3, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(5, 0)`. -/
theorem supply_7_10 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (5, 0) =
      literalQ (3, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(5, 1)`. -/
theorem supply_7_11 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (5, 1) =
      literalQ (3, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(6, 0)`. -/
theorem supply_7_12 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (6, 0) =
      literalQ (3, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(6, 1)`. -/
theorem supply_7_13 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (6, 1) =
      literalQ (3, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(7, 0)`. -/
theorem supply_7_14 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (7, 0) =
      literalQ (3, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(7, 1)`. -/
theorem supply_7_15 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (7, 1) =
      literalQ (3, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(8, 0)`. -/
theorem supply_7_16 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (8, 0) =
      literalQ (3, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(8, 1)`. -/
theorem supply_7_17 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (8, 1) =
      literalQ (3, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(9, 0)`. -/
theorem supply_7_18 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (9, 0) =
      literalQ (3, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(3, 1)` and column `(9, 1)`. -/
theorem supply_7_19 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) (9, 1) =
      literalQ (3, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(3, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_7 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) j =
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
  · exact supply_7_8
  · exact supply_7_9
  · exact supply_7_10
  · exact supply_7_11
  · exact supply_7_12
  · exact supply_7_13
  · exact supply_7_14
  · exact supply_7_15
  · exact supply_7_16
  · exact supply_7_17
  · exact supply_7_18
  · exact supply_7_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(0, 0)`. -/
theorem supply_8_0 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (0, 0) =
      literalQ (4, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_8, lookup_literalQ_8_0] using supply_0_8

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(0, 1)`. -/
theorem supply_8_1 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (0, 1) =
      literalQ (4, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_8, lookup_literalQ_8_1] using supply_1_8

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(1, 0)`. -/
theorem supply_8_2 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (1, 0) =
      literalQ (4, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_8, lookup_literalQ_8_2] using supply_2_8

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(1, 1)`. -/
theorem supply_8_3 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (1, 1) =
      literalQ (4, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_8, lookup_literalQ_8_3] using supply_3_8

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(2, 0)`. -/
theorem supply_8_4 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (2, 0) =
      literalQ (4, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_8, lookup_literalQ_8_4] using supply_4_8

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(2, 1)`. -/
theorem supply_8_5 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (2, 1) =
      literalQ (4, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_8, lookup_literalQ_8_5] using supply_5_8

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(3, 0)`. -/
theorem supply_8_6 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (3, 0) =
      literalQ (4, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_8, lookup_literalQ_8_6] using supply_6_8

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(3, 1)`. -/
theorem supply_8_7 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (3, 1) =
      literalQ (4, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_8, lookup_literalQ_8_7] using supply_7_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(4, 0)`. -/
theorem supply_8_8 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (4, 0) =
      literalQ (4, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(4, 1)`. -/
theorem supply_8_9 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (4, 1) =
      literalQ (4, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(5, 0)`. -/
theorem supply_8_10 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (5, 0) =
      literalQ (4, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(5, 1)`. -/
theorem supply_8_11 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (5, 1) =
      literalQ (4, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(6, 0)`. -/
theorem supply_8_12 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (6, 0) =
      literalQ (4, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(6, 1)`. -/
theorem supply_8_13 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (6, 1) =
      literalQ (4, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(7, 0)`. -/
theorem supply_8_14 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (7, 0) =
      literalQ (4, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(7, 1)`. -/
theorem supply_8_15 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (7, 1) =
      literalQ (4, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(8, 0)`. -/
theorem supply_8_16 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (8, 0) =
      literalQ (4, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(8, 1)`. -/
theorem supply_8_17 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (8, 1) =
      literalQ (4, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(9, 0)`. -/
theorem supply_8_18 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (9, 0) =
      literalQ (4, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 0)` and column `(9, 1)`. -/
theorem supply_8_19 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) (9, 1) =
      literalQ (4, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(4, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_8 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) j =
      literalQ (4, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_8_0
  · exact supply_8_1
  · exact supply_8_2
  · exact supply_8_3
  · exact supply_8_4
  · exact supply_8_5
  · exact supply_8_6
  · exact supply_8_7
  · exact supply_8_8
  · exact supply_8_9
  · exact supply_8_10
  · exact supply_8_11
  · exact supply_8_12
  · exact supply_8_13
  · exact supply_8_14
  · exact supply_8_15
  · exact supply_8_16
  · exact supply_8_17
  · exact supply_8_18
  · exact supply_8_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(0, 0)`. -/
theorem supply_9_0 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (0, 0) =
      literalQ (4, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_9, lookup_literalQ_9_0] using supply_0_9

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(0, 1)`. -/
theorem supply_9_1 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (0, 1) =
      literalQ (4, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_9, lookup_literalQ_9_1] using supply_1_9

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(1, 0)`. -/
theorem supply_9_2 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (1, 0) =
      literalQ (4, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_9, lookup_literalQ_9_2] using supply_2_9

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(1, 1)`. -/
theorem supply_9_3 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (1, 1) =
      literalQ (4, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_9, lookup_literalQ_9_3] using supply_3_9

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(2, 0)`. -/
theorem supply_9_4 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (2, 0) =
      literalQ (4, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_9, lookup_literalQ_9_4] using supply_4_9

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(2, 1)`. -/
theorem supply_9_5 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (2, 1) =
      literalQ (4, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_9, lookup_literalQ_9_5] using supply_5_9

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(3, 0)`. -/
theorem supply_9_6 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (3, 0) =
      literalQ (4, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_9, lookup_literalQ_9_6] using supply_6_9

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(3, 1)`. -/
theorem supply_9_7 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (3, 1) =
      literalQ (4, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_9, lookup_literalQ_9_7] using supply_7_9

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(4, 0)`. -/
theorem supply_9_8 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (4, 0) =
      literalQ (4, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_9, lookup_literalQ_9_8] using supply_8_9

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(4, 1)`. -/
theorem supply_9_9 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (4, 1) =
      literalQ (4, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(5, 0)`. -/
theorem supply_9_10 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (5, 0) =
      literalQ (4, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(5, 1)`. -/
theorem supply_9_11 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (5, 1) =
      literalQ (4, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(6, 0)`. -/
theorem supply_9_12 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (6, 0) =
      literalQ (4, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(6, 1)`. -/
theorem supply_9_13 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (6, 1) =
      literalQ (4, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(7, 0)`. -/
theorem supply_9_14 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (7, 0) =
      literalQ (4, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(7, 1)`. -/
theorem supply_9_15 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (7, 1) =
      literalQ (4, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(8, 0)`. -/
theorem supply_9_16 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (8, 0) =
      literalQ (4, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(8, 1)`. -/
theorem supply_9_17 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (8, 1) =
      literalQ (4, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(9, 0)`. -/
theorem supply_9_18 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (9, 0) =
      literalQ (4, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(4, 1)` and column `(9, 1)`. -/
theorem supply_9_19 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) (9, 1) =
      literalQ (4, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(4, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_9 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) j =
      literalQ (4, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_9_0
  · exact supply_9_1
  · exact supply_9_2
  · exact supply_9_3
  · exact supply_9_4
  · exact supply_9_5
  · exact supply_9_6
  · exact supply_9_7
  · exact supply_9_8
  · exact supply_9_9
  · exact supply_9_10
  · exact supply_9_11
  · exact supply_9_12
  · exact supply_9_13
  · exact supply_9_14
  · exact supply_9_15
  · exact supply_9_16
  · exact supply_9_17
  · exact supply_9_18
  · exact supply_9_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(0, 0)`. -/
theorem supply_10_0 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (0, 0) =
      literalQ (5, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_10, lookup_literalQ_10_0] using supply_0_10

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(0, 1)`. -/
theorem supply_10_1 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (0, 1) =
      literalQ (5, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_10, lookup_literalQ_10_1] using supply_1_10

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(1, 0)`. -/
theorem supply_10_2 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (1, 0) =
      literalQ (5, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_10, lookup_literalQ_10_2] using supply_2_10

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(1, 1)`. -/
theorem supply_10_3 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (1, 1) =
      literalQ (5, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_10, lookup_literalQ_10_3] using supply_3_10

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(2, 0)`. -/
theorem supply_10_4 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (2, 0) =
      literalQ (5, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_10, lookup_literalQ_10_4] using supply_4_10

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(2, 1)`. -/
theorem supply_10_5 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (2, 1) =
      literalQ (5, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_10, lookup_literalQ_10_5] using supply_5_10

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(3, 0)`. -/
theorem supply_10_6 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (3, 0) =
      literalQ (5, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_10, lookup_literalQ_10_6] using supply_6_10

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(3, 1)`. -/
theorem supply_10_7 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (3, 1) =
      literalQ (5, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_10, lookup_literalQ_10_7] using supply_7_10

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(4, 0)`. -/
theorem supply_10_8 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (4, 0) =
      literalQ (5, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_10, lookup_literalQ_10_8] using supply_8_10

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(4, 1)`. -/
theorem supply_10_9 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (4, 1) =
      literalQ (5, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_10, lookup_literalQ_10_9] using supply_9_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(5, 0)`. -/
theorem supply_10_10 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (5, 0) =
      literalQ (5, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(5, 1)`. -/
theorem supply_10_11 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (5, 1) =
      literalQ (5, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(6, 0)`. -/
theorem supply_10_12 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (6, 0) =
      literalQ (5, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(6, 1)`. -/
theorem supply_10_13 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (6, 1) =
      literalQ (5, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(7, 0)`. -/
theorem supply_10_14 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (7, 0) =
      literalQ (5, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(7, 1)`. -/
theorem supply_10_15 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (7, 1) =
      literalQ (5, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(8, 0)`. -/
theorem supply_10_16 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (8, 0) =
      literalQ (5, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(8, 1)`. -/
theorem supply_10_17 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (8, 1) =
      literalQ (5, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(9, 0)`. -/
theorem supply_10_18 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (9, 0) =
      literalQ (5, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 0)` and column `(9, 1)`. -/
theorem supply_10_19 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) (9, 1) =
      literalQ (5, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(5, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_10 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) j =
      literalQ (5, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_10_0
  · exact supply_10_1
  · exact supply_10_2
  · exact supply_10_3
  · exact supply_10_4
  · exact supply_10_5
  · exact supply_10_6
  · exact supply_10_7
  · exact supply_10_8
  · exact supply_10_9
  · exact supply_10_10
  · exact supply_10_11
  · exact supply_10_12
  · exact supply_10_13
  · exact supply_10_14
  · exact supply_10_15
  · exact supply_10_16
  · exact supply_10_17
  · exact supply_10_18
  · exact supply_10_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(0, 0)`. -/
theorem supply_11_0 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (0, 0) =
      literalQ (5, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_11, lookup_literalQ_11_0] using supply_0_11

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(0, 1)`. -/
theorem supply_11_1 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (0, 1) =
      literalQ (5, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_11, lookup_literalQ_11_1] using supply_1_11

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(1, 0)`. -/
theorem supply_11_2 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (1, 0) =
      literalQ (5, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_11, lookup_literalQ_11_2] using supply_2_11

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(1, 1)`. -/
theorem supply_11_3 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (1, 1) =
      literalQ (5, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_11, lookup_literalQ_11_3] using supply_3_11

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(2, 0)`. -/
theorem supply_11_4 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (2, 0) =
      literalQ (5, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_11, lookup_literalQ_11_4] using supply_4_11

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(2, 1)`. -/
theorem supply_11_5 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (2, 1) =
      literalQ (5, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_11, lookup_literalQ_11_5] using supply_5_11

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(3, 0)`. -/
theorem supply_11_6 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (3, 0) =
      literalQ (5, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_11, lookup_literalQ_11_6] using supply_6_11

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(3, 1)`. -/
theorem supply_11_7 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (3, 1) =
      literalQ (5, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_11, lookup_literalQ_11_7] using supply_7_11

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(4, 0)`. -/
theorem supply_11_8 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (4, 0) =
      literalQ (5, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_11, lookup_literalQ_11_8] using supply_8_11

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(4, 1)`. -/
theorem supply_11_9 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (4, 1) =
      literalQ (5, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_11, lookup_literalQ_11_9] using supply_9_11

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(5, 0)`. -/
theorem supply_11_10 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (5, 0) =
      literalQ (5, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_11, lookup_literalQ_11_10] using supply_10_11

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(5, 1)`. -/
theorem supply_11_11 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (5, 1) =
      literalQ (5, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(6, 0)`. -/
theorem supply_11_12 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (6, 0) =
      literalQ (5, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(6, 1)`. -/
theorem supply_11_13 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (6, 1) =
      literalQ (5, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(7, 0)`. -/
theorem supply_11_14 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (7, 0) =
      literalQ (5, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(7, 1)`. -/
theorem supply_11_15 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (7, 1) =
      literalQ (5, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(8, 0)`. -/
theorem supply_11_16 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (8, 0) =
      literalQ (5, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(8, 1)`. -/
theorem supply_11_17 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (8, 1) =
      literalQ (5, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(9, 0)`. -/
theorem supply_11_18 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (9, 0) =
      literalQ (5, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(5, 1)` and column `(9, 1)`. -/
theorem supply_11_19 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) (9, 1) =
      literalQ (5, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(5, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_11 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) j =
      literalQ (5, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_11_0
  · exact supply_11_1
  · exact supply_11_2
  · exact supply_11_3
  · exact supply_11_4
  · exact supply_11_5
  · exact supply_11_6
  · exact supply_11_7
  · exact supply_11_8
  · exact supply_11_9
  · exact supply_11_10
  · exact supply_11_11
  · exact supply_11_12
  · exact supply_11_13
  · exact supply_11_14
  · exact supply_11_15
  · exact supply_11_16
  · exact supply_11_17
  · exact supply_11_18
  · exact supply_11_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(0, 0)`. -/
theorem supply_12_0 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (0, 0) =
      literalQ (6, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_12, lookup_literalQ_12_0] using supply_0_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(0, 1)`. -/
theorem supply_12_1 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (0, 1) =
      literalQ (6, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_12, lookup_literalQ_12_1] using supply_1_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(1, 0)`. -/
theorem supply_12_2 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (1, 0) =
      literalQ (6, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_12, lookup_literalQ_12_2] using supply_2_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(1, 1)`. -/
theorem supply_12_3 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (1, 1) =
      literalQ (6, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_12, lookup_literalQ_12_3] using supply_3_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(2, 0)`. -/
theorem supply_12_4 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (2, 0) =
      literalQ (6, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_12, lookup_literalQ_12_4] using supply_4_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(2, 1)`. -/
theorem supply_12_5 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (2, 1) =
      literalQ (6, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_12, lookup_literalQ_12_5] using supply_5_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(3, 0)`. -/
theorem supply_12_6 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (3, 0) =
      literalQ (6, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_12, lookup_literalQ_12_6] using supply_6_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(3, 1)`. -/
theorem supply_12_7 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (3, 1) =
      literalQ (6, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_12, lookup_literalQ_12_7] using supply_7_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(4, 0)`. -/
theorem supply_12_8 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (4, 0) =
      literalQ (6, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_12, lookup_literalQ_12_8] using supply_8_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(4, 1)`. -/
theorem supply_12_9 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (4, 1) =
      literalQ (6, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_12, lookup_literalQ_12_9] using supply_9_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(5, 0)`. -/
theorem supply_12_10 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (5, 0) =
      literalQ (6, 0) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_12, lookup_literalQ_12_10] using supply_10_12

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(5, 1)`. -/
theorem supply_12_11 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (5, 1) =
      literalQ (6, 0) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_12, lookup_literalQ_12_11] using supply_11_12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(6, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_12 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (6, 0) =
      literalQ (6, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(6, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_13 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (6, 1) =
      literalQ (6, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(7, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_14 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (7, 0) =
      literalQ (6, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(7, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_15 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (7, 1) =
      literalQ (6, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(8, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_16 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (8, 0) =
      literalQ (6, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(8, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_17 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (8, 1) =
      literalQ (6, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(9, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_18 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (9, 0) =
      literalQ (6, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 0)` and column `(9, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_19 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) (9, 1) =
      literalQ (6, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(6, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_12 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) j =
      literalQ (6, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_12_0
  · exact supply_12_1
  · exact supply_12_2
  · exact supply_12_3
  · exact supply_12_4
  · exact supply_12_5
  · exact supply_12_6
  · exact supply_12_7
  · exact supply_12_8
  · exact supply_12_9
  · exact supply_12_10
  · exact supply_12_11
  · exact supply_12_12
  · exact supply_12_13
  · exact supply_12_14
  · exact supply_12_15
  · exact supply_12_16
  · exact supply_12_17
  · exact supply_12_18
  · exact supply_12_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(0, 0)`. -/
theorem supply_13_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (0, 0) =
    literalQ (6, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_13, lookup_literalQ_13_0] using supply_0_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(0, 1)`. -/
theorem supply_13_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (0, 1) =
    literalQ (6, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_13, lookup_literalQ_13_1] using supply_1_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(1, 0)`. -/
theorem supply_13_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (1, 0) =
    literalQ (6, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_13, lookup_literalQ_13_2] using supply_2_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(1, 1)`. -/
theorem supply_13_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (1, 1) =
    literalQ (6, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_13, lookup_literalQ_13_3] using supply_3_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(2, 0)`. -/
theorem supply_13_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (2, 0) =
    literalQ (6, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_13, lookup_literalQ_13_4] using supply_4_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(2, 1)`. -/
theorem supply_13_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (2, 1) =
    literalQ (6, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_13, lookup_literalQ_13_5] using supply_5_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(3, 0)`. -/
theorem supply_13_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (3, 0) =
    literalQ (6, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_13, lookup_literalQ_13_6] using supply_6_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(3, 1)`. -/
theorem supply_13_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (3, 1) =
    literalQ (6, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_13, lookup_literalQ_13_7] using supply_7_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(4, 0)`. -/
theorem supply_13_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (4, 0) =
    literalQ (6, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_13, lookup_literalQ_13_8] using supply_8_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(4, 1)`. -/
theorem supply_13_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (4, 1) =
    literalQ (6, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_13, lookup_literalQ_13_9] using supply_9_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(5, 0)`. -/
theorem supply_13_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (5, 0) =
    literalQ (6, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_13, lookup_literalQ_13_10] using supply_10_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(5, 1)`. -/
theorem supply_13_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (5, 1) =
    literalQ (6, 1) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_13, lookup_literalQ_13_11] using supply_11_13

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(6, 0)`. -/
theorem supply_13_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (6, 0) =
    literalQ (6, 1) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_13, lookup_literalQ_13_12] using supply_12_13

-- The remaining entries are computed by symbolic sparse expansion.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(6, 1)`. -/
theorem supply_13_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (6, 1) =
    literalQ (6, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(7, 0)`. -/
theorem supply_13_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (7, 0) =
    literalQ (6, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(7, 1)`. -/
theorem supply_13_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (7, 1) =
    literalQ (6, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(8, 0)`. -/
theorem supply_13_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (8, 0) =
    literalQ (6, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(8, 1)`. -/
theorem supply_13_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (8, 1) =
    literalQ (6, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(9, 0)`. -/
theorem supply_13_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (9, 0) =
    literalQ (6, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(6, 1)` and column `(9, 1)`. -/
theorem supply_13_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) (9, 1) =
    literalQ (6, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(6, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_13 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) j =
      literalQ (6, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_13_0
  · exact supply_13_1
  · exact supply_13_2
  · exact supply_13_3
  · exact supply_13_4
  · exact supply_13_5
  · exact supply_13_6
  · exact supply_13_7
  · exact supply_13_8
  · exact supply_13_9
  · exact supply_13_10
  · exact supply_13_11
  · exact supply_13_12
  · exact supply_13_13
  · exact supply_13_14
  · exact supply_13_15
  · exact supply_13_16
  · exact supply_13_17
  · exact supply_13_18
  · exact supply_13_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(0, 0)`. -/
theorem supply_14_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (0, 0) =
    literalQ (7, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_14, lookup_literalQ_14_0] using supply_0_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(0, 1)`. -/
theorem supply_14_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (0, 1) =
    literalQ (7, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_14, lookup_literalQ_14_1] using supply_1_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(1, 0)`. -/
theorem supply_14_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (1, 0) =
    literalQ (7, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_14, lookup_literalQ_14_2] using supply_2_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(1, 1)`. -/
theorem supply_14_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (1, 1) =
    literalQ (7, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_14, lookup_literalQ_14_3] using supply_3_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(2, 0)`. -/
theorem supply_14_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (2, 0) =
    literalQ (7, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_14, lookup_literalQ_14_4] using supply_4_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(2, 1)`. -/
theorem supply_14_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (2, 1) =
    literalQ (7, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_14, lookup_literalQ_14_5] using supply_5_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(3, 0)`. -/
theorem supply_14_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (3, 0) =
    literalQ (7, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_14, lookup_literalQ_14_6] using supply_6_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(3, 1)`. -/
theorem supply_14_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (3, 1) =
    literalQ (7, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_14, lookup_literalQ_14_7] using supply_7_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(4, 0)`. -/
theorem supply_14_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (4, 0) =
    literalQ (7, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_14, lookup_literalQ_14_8] using supply_8_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(4, 1)`. -/
theorem supply_14_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (4, 1) =
    literalQ (7, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_14, lookup_literalQ_14_9] using supply_9_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(5, 0)`. -/
theorem supply_14_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (5, 0) =
    literalQ (7, 0) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_14, lookup_literalQ_14_10] using supply_10_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(5, 1)`. -/
theorem supply_14_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (5, 1) =
    literalQ (7, 0) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_14, lookup_literalQ_14_11] using supply_11_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(6, 0)`. -/
theorem supply_14_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (6, 0) =
    literalQ (7, 0) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_14, lookup_literalQ_14_12] using supply_12_14

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(6, 1)`. -/
theorem supply_14_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (6, 1) =
    literalQ (7, 0) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_14, lookup_literalQ_14_13] using supply_13_14

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(7, 0)`. -/
theorem supply_14_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (7, 0) =
    literalQ (7, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(7, 1)`. -/
theorem supply_14_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (7, 1) =
    literalQ (7, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(8, 0)`. -/
theorem supply_14_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (8, 0) =
    literalQ (7, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(8, 1)`. -/
theorem supply_14_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (8, 1) =
    literalQ (7, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(9, 0)`. -/
theorem supply_14_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (9, 0) =
    literalQ (7, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 0)` and column `(9, 1)`. -/
theorem supply_14_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) (9, 1) =
    literalQ (7, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(7, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_14 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) j =
      literalQ (7, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_14_0
  · exact supply_14_1
  · exact supply_14_2
  · exact supply_14_3
  · exact supply_14_4
  · exact supply_14_5
  · exact supply_14_6
  · exact supply_14_7
  · exact supply_14_8
  · exact supply_14_9
  · exact supply_14_10
  · exact supply_14_11
  · exact supply_14_12
  · exact supply_14_13
  · exact supply_14_14
  · exact supply_14_15
  · exact supply_14_16
  · exact supply_14_17
  · exact supply_14_18
  · exact supply_14_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(0, 0)`. -/
theorem supply_15_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (0, 0) =
    literalQ (7, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_15, lookup_literalQ_15_0] using supply_0_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(0, 1)`. -/
theorem supply_15_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (0, 1) =
    literalQ (7, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_15, lookup_literalQ_15_1] using supply_1_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(1, 0)`. -/
theorem supply_15_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (1, 0) =
    literalQ (7, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_15, lookup_literalQ_15_2] using supply_2_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(1, 1)`. -/
theorem supply_15_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (1, 1) =
    literalQ (7, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_15, lookup_literalQ_15_3] using supply_3_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(2, 0)`. -/
theorem supply_15_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (2, 0) =
    literalQ (7, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_15, lookup_literalQ_15_4] using supply_4_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(2, 1)`. -/
theorem supply_15_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (2, 1) =
    literalQ (7, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_15, lookup_literalQ_15_5] using supply_5_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(3, 0)`. -/
theorem supply_15_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (3, 0) =
    literalQ (7, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_15, lookup_literalQ_15_6] using supply_6_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(3, 1)`. -/
theorem supply_15_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (3, 1) =
    literalQ (7, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_15, lookup_literalQ_15_7] using supply_7_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(4, 0)`. -/
theorem supply_15_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (4, 0) =
    literalQ (7, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_15, lookup_literalQ_15_8] using supply_8_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(4, 1)`. -/
theorem supply_15_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (4, 1) =
    literalQ (7, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_15, lookup_literalQ_15_9] using supply_9_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(5, 0)`. -/
theorem supply_15_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (5, 0) =
    literalQ (7, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_15, lookup_literalQ_15_10] using supply_10_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(5, 1)`. -/
theorem supply_15_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (5, 1) =
    literalQ (7, 1) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_15, lookup_literalQ_15_11] using supply_11_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(6, 0)`. -/
theorem supply_15_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (6, 0) =
    literalQ (7, 1) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_15, lookup_literalQ_15_12] using supply_12_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(6, 1)`. -/
theorem supply_15_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (6, 1) =
    literalQ (7, 1) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_15, lookup_literalQ_15_13] using supply_13_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(7, 0)`. -/
theorem supply_15_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (7, 0) =
    literalQ (7, 1) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_15, lookup_literalQ_15_14] using supply_14_15

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(7, 1)`. -/
theorem supply_15_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (7, 1) =
    literalQ (7, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(8, 0)`. -/
theorem supply_15_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (8, 0) =
    literalQ (7, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(8, 1)`. -/
theorem supply_15_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (8, 1) =
    literalQ (7, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(9, 0)`. -/
theorem supply_15_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (9, 0) =
    literalQ (7, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(7, 1)` and column `(9, 1)`. -/
theorem supply_15_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) (9, 1) =
    literalQ (7, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(7, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_15 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) j =
      literalQ (7, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_15_0
  · exact supply_15_1
  · exact supply_15_2
  · exact supply_15_3
  · exact supply_15_4
  · exact supply_15_5
  · exact supply_15_6
  · exact supply_15_7
  · exact supply_15_8
  · exact supply_15_9
  · exact supply_15_10
  · exact supply_15_11
  · exact supply_15_12
  · exact supply_15_13
  · exact supply_15_14
  · exact supply_15_15
  · exact supply_15_16
  · exact supply_15_17
  · exact supply_15_18
  · exact supply_15_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(0, 0)`. -/
theorem supply_16_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (0, 0) =
    literalQ (8, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_16, lookup_literalQ_16_0] using supply_0_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(0, 1)`. -/
theorem supply_16_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (0, 1) =
    literalQ (8, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_16, lookup_literalQ_16_1] using supply_1_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(1, 0)`. -/
theorem supply_16_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (1, 0) =
    literalQ (8, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_16, lookup_literalQ_16_2] using supply_2_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(1, 1)`. -/
theorem supply_16_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (1, 1) =
    literalQ (8, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_16, lookup_literalQ_16_3] using supply_3_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(2, 0)`. -/
theorem supply_16_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (2, 0) =
    literalQ (8, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_16, lookup_literalQ_16_4] using supply_4_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(2, 1)`. -/
theorem supply_16_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (2, 1) =
    literalQ (8, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_16, lookup_literalQ_16_5] using supply_5_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(3, 0)`. -/
theorem supply_16_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (3, 0) =
    literalQ (8, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_16, lookup_literalQ_16_6] using supply_6_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(3, 1)`. -/
theorem supply_16_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (3, 1) =
    literalQ (8, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_16, lookup_literalQ_16_7] using supply_7_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(4, 0)`. -/
theorem supply_16_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (4, 0) =
    literalQ (8, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_16, lookup_literalQ_16_8] using supply_8_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(4, 1)`. -/
theorem supply_16_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (4, 1) =
    literalQ (8, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_16, lookup_literalQ_16_9] using supply_9_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(5, 0)`. -/
theorem supply_16_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (5, 0) =
    literalQ (8, 0) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_16, lookup_literalQ_16_10] using supply_10_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(5, 1)`. -/
theorem supply_16_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (5, 1) =
    literalQ (8, 0) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_16, lookup_literalQ_16_11] using supply_11_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(6, 0)`. -/
theorem supply_16_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (6, 0) =
    literalQ (8, 0) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_16, lookup_literalQ_16_12] using supply_12_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(6, 1)`. -/
theorem supply_16_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (6, 1) =
    literalQ (8, 0) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_16, lookup_literalQ_16_13] using supply_13_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(7, 0)`. -/
theorem supply_16_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (7, 0) =
    literalQ (8, 0) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_16, lookup_literalQ_16_14] using supply_14_16

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(7, 1)`. -/
theorem supply_16_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (7, 1) =
    literalQ (8, 0) (7, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_15_16, lookup_literalQ_16_15] using supply_15_16

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(8, 0)`.
Symbolic sparse expansion gives the exact rational value of the entry. -/
theorem supply_16_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (8, 0) =
    literalQ (8, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(8, 1)`.
Symbolic sparse expansion gives the exact rational value of the entry. -/
theorem supply_16_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (8, 1) =
    literalQ (8, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(9, 0)`.
Symbolic sparse expansion gives the exact rational value of the entry. -/
theorem supply_16_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (9, 0) =
    literalQ (8, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 0)` and column `(9, 1)`.
Symbolic sparse expansion gives the exact rational value of the entry. -/
theorem supply_16_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) (9, 1) =
    literalQ (8, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(8, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_16 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) j =
      literalQ (8, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_16_0
  · exact supply_16_1
  · exact supply_16_2
  · exact supply_16_3
  · exact supply_16_4
  · exact supply_16_5
  · exact supply_16_6
  · exact supply_16_7
  · exact supply_16_8
  · exact supply_16_9
  · exact supply_16_10
  · exact supply_16_11
  · exact supply_16_12
  · exact supply_16_13
  · exact supply_16_14
  · exact supply_16_15
  · exact supply_16_16
  · exact supply_16_17
  · exact supply_16_18
  · exact supply_16_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(0, 0)`. -/
theorem supply_17_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (0, 0) =
    literalQ (8, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_17, lookup_literalQ_17_0] using supply_0_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(0, 1)`. -/
theorem supply_17_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (0, 1) =
    literalQ (8, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_17, lookup_literalQ_17_1] using supply_1_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(1, 0)`. -/
theorem supply_17_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (1, 0) =
    literalQ (8, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_17, lookup_literalQ_17_2] using supply_2_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(1, 1)`. -/
theorem supply_17_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (1, 1) =
    literalQ (8, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_17, lookup_literalQ_17_3] using supply_3_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(2, 0)`. -/
theorem supply_17_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (2, 0) =
    literalQ (8, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_17, lookup_literalQ_17_4] using supply_4_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(2, 1)`. -/
theorem supply_17_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (2, 1) =
    literalQ (8, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_17, lookup_literalQ_17_5] using supply_5_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(3, 0)`. -/
theorem supply_17_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (3, 0) =
    literalQ (8, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_17, lookup_literalQ_17_6] using supply_6_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(3, 1)`. -/
theorem supply_17_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (3, 1) =
    literalQ (8, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_17, lookup_literalQ_17_7] using supply_7_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(4, 0)`. -/
theorem supply_17_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (4, 0) =
    literalQ (8, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_17, lookup_literalQ_17_8] using supply_8_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(4, 1)`. -/
theorem supply_17_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (4, 1) =
    literalQ (8, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_17, lookup_literalQ_17_9] using supply_9_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(5, 0)`. -/
theorem supply_17_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (5, 0) =
    literalQ (8, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_17, lookup_literalQ_17_10] using supply_10_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(5, 1)`. -/
theorem supply_17_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (5, 1) =
    literalQ (8, 1) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_17, lookup_literalQ_17_11] using supply_11_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(6, 0)`. -/
theorem supply_17_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (6, 0) =
    literalQ (8, 1) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_17, lookup_literalQ_17_12] using supply_12_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(6, 1)`. -/
theorem supply_17_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (6, 1) =
    literalQ (8, 1) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_17, lookup_literalQ_17_13] using supply_13_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(7, 0)`. -/
theorem supply_17_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (7, 0) =
    literalQ (8, 1) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_17, lookup_literalQ_17_14] using supply_14_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(7, 1)`. -/
theorem supply_17_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (7, 1) =
    literalQ (8, 1) (7, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_15_17, lookup_literalQ_17_15] using supply_15_17

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(8, 0)`. -/
theorem supply_17_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (8, 0) =
    literalQ (8, 1) (8, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_16_17, lookup_literalQ_17_16] using supply_16_17

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(8, 1)`.
Symbolic sparse expansion gives the exact rational value of the entry. -/
theorem supply_17_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (8, 1) =
    literalQ (8, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(9, 0)`.
Symbolic sparse expansion gives the exact rational value of the entry. -/
theorem supply_17_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (9, 0) =
    literalQ (8, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(8, 1)` and column `(9, 1)`.
Symbolic sparse expansion gives the exact rational value of the entry. -/
theorem supply_17_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) (9, 1) =
    literalQ (8, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(8, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_17 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) j =
      literalQ (8, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_17_0
  · exact supply_17_1
  · exact supply_17_2
  · exact supply_17_3
  · exact supply_17_4
  · exact supply_17_5
  · exact supply_17_6
  · exact supply_17_7
  · exact supply_17_8
  · exact supply_17_9
  · exact supply_17_10
  · exact supply_17_11
  · exact supply_17_12
  · exact supply_17_13
  · exact supply_17_14
  · exact supply_17_15
  · exact supply_17_16
  · exact supply_17_17
  · exact supply_17_18
  · exact supply_17_19

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(0, 0)`. -/
theorem supply_18_0 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (0, 0) =
    literalQ (9, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_18, lookup_literalQ_18_0] using supply_0_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(0, 1)`. -/
theorem supply_18_1 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (0, 1) =
    literalQ (9, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_18, lookup_literalQ_18_1] using supply_1_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(1, 0)`. -/
theorem supply_18_2 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (1, 0) =
    literalQ (9, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_18, lookup_literalQ_18_2] using supply_2_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(1, 1)`. -/
theorem supply_18_3 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (1, 1) =
    literalQ (9, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_18, lookup_literalQ_18_3] using supply_3_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(2, 0)`. -/
theorem supply_18_4 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (2, 0) =
    literalQ (9, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_18, lookup_literalQ_18_4] using supply_4_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(2, 1)`. -/
theorem supply_18_5 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (2, 1) =
    literalQ (9, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_18, lookup_literalQ_18_5] using supply_5_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(3, 0)`. -/
theorem supply_18_6 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (3, 0) =
    literalQ (9, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_18, lookup_literalQ_18_6] using supply_6_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(3, 1)`. -/
theorem supply_18_7 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (3, 1) =
    literalQ (9, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_18, lookup_literalQ_18_7] using supply_7_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(4, 0)`. -/
theorem supply_18_8 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (4, 0) =
    literalQ (9, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_18, lookup_literalQ_18_8] using supply_8_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(4, 1)`. -/
theorem supply_18_9 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (4, 1) =
    literalQ (9, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_18, lookup_literalQ_18_9] using supply_9_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(5, 0)`. -/
theorem supply_18_10 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (5, 0) =
    literalQ (9, 0) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_18, lookup_literalQ_18_10] using supply_10_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(5, 1)`. -/
theorem supply_18_11 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (5, 1) =
    literalQ (9, 0) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_18, lookup_literalQ_18_11] using supply_11_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(6, 0)`. -/
theorem supply_18_12 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (6, 0) =
    literalQ (9, 0) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_18, lookup_literalQ_18_12] using supply_12_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(6, 1)`. -/
theorem supply_18_13 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (6, 1) =
    literalQ (9, 0) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_18, lookup_literalQ_18_13] using supply_13_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(7, 0)`. -/
theorem supply_18_14 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (7, 0) =
    literalQ (9, 0) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_18, lookup_literalQ_18_14] using supply_14_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(7, 1)`. -/
theorem supply_18_15 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (7, 1) =
    literalQ (9, 0) (7, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_15_18, lookup_literalQ_18_15] using supply_15_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(8, 0)`. -/
theorem supply_18_16 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (8, 0) =
    literalQ (9, 0) (8, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_16_18, lookup_literalQ_18_16] using supply_16_18

/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(8, 1)`. -/
theorem supply_18_17 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (8, 1) =
    literalQ (9, 0) (8, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_17_18, lookup_literalQ_18_17] using supply_17_18

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(9, 0)`.
Symbolic sparse expansion gives the exact rational value of the entry. -/
theorem supply_18_18 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (9, 0) =
    literalQ (9, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 0)` and column `(9, 1)`.
Symbolic sparse expansion gives the exact rational value of the entry. -/
theorem supply_18_19 : supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) (9, 1) =
    literalQ (9, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(9, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_18 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) j =
      literalQ (9, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_18_0
  · exact supply_18_1
  · exact supply_18_2
  · exact supply_18_3
  · exact supply_18_4
  · exact supply_18_5
  · exact supply_18_6
  · exact supply_18_7
  · exact supply_18_8
  · exact supply_18_9
  · exact supply_18_10
  · exact supply_18_11
  · exact supply_18_12
  · exact supply_18_13
  · exact supply_18_14
  · exact supply_18_15
  · exact supply_18_16
  · exact supply_18_17
  · exact supply_18_18
  · exact supply_18_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(0, 0)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_0 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (0, 0) =
      literalQ (9, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_19, lookup_literalQ_19_0] using supply_0_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(0, 1)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_1 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (0, 1) =
      literalQ (9, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_19, lookup_literalQ_19_1] using supply_1_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(1, 0)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_2 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (1, 0) =
      literalQ (9, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_19, lookup_literalQ_19_2] using supply_2_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(1, 1)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_3 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (1, 1) =
      literalQ (9, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_19, lookup_literalQ_19_3] using supply_3_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(2, 0)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_4 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (2, 0) =
      literalQ (9, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_19, lookup_literalQ_19_4] using supply_4_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(2, 1)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_5 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (2, 1) =
      literalQ (9, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_19, lookup_literalQ_19_5] using supply_5_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(3, 0)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_6 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (3, 0) =
      literalQ (9, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_19, lookup_literalQ_19_6] using supply_6_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(3, 1)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_7 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (3, 1) =
      literalQ (9, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_19, lookup_literalQ_19_7] using supply_7_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(4, 0)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_8 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (4, 0) =
      literalQ (9, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_19, lookup_literalQ_19_8] using supply_8_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(4, 1)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_9 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (4, 1) =
      literalQ (9, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_19, lookup_literalQ_19_9] using supply_9_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(5, 0)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_10 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (5, 0) =
      literalQ (9, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_19, lookup_literalQ_19_10] using supply_10_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(5, 1)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_11 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (5, 1) =
      literalQ (9, 1) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_19, lookup_literalQ_19_11] using supply_11_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(6, 0)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_12 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (6, 0) =
      literalQ (9, 1) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_19, lookup_literalQ_19_12] using supply_12_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(6, 1)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_13 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (6, 1) =
      literalQ (9, 1) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_19, lookup_literalQ_19_13] using supply_13_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(7, 0)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_14 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (7, 0) =
      literalQ (9, 1) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_19, lookup_literalQ_19_14] using supply_14_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(7, 1)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_15 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (7, 1) =
      literalQ (9, 1) (7, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_15_19, lookup_literalQ_19_15] using supply_15_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(8, 0)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_16 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (8, 0) =
      literalQ (9, 1) (8, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_16_19, lookup_literalQ_19_16] using supply_16_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(8, 1)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_17 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (8, 1) =
      literalQ (9, 1) (8, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_17_19, lookup_literalQ_19_17] using supply_17_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(9, 0)`.
Symmetry gives agreement from the transposed entry. -/
theorem supply_19_18 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (9, 0) =
      literalQ (9, 1) (9, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_18_19, lookup_literalQ_19_18] using supply_18_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-eight
certificate agrees with the literal table at row `(9, 1)` and column `(9, 1)`.
Symbolic sparse expansion gives the exact rational value of the entry. -/
theorem supply_19_19 :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) (9, 1) =
      literalQ (9, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-eight certificate, row `(9, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_19 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) j =
      literalQ (9, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_19_0
  · exact supply_19_1
  · exact supply_19_2
  · exact supply_19_3
  · exact supply_19_4
  · exact supply_19_5
  · exact supply_19_6
  · exact supply_19_7
  · exact supply_19_8
  · exact supply_19_9
  · exact supply_19_10
  · exact supply_19_11
  · exact supply_19_12
  · exact supply_19_13
  · exact supply_19_14
  · exact supply_19_15
  · exact supply_19_16
  · exact supply_19_17
  · exact supply_19_18
  · exact supply_19_19

/-- At the memory-eight lower endpoint `47/25`, every entry of the exact rational
supply table agrees with the supply matrix reconstructed from the quadratic definition. -/
theorem supplyMatrix_eq : supplyMatrix caseFour (endpointGamma caseFour .lower) = literalQ := by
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
  · exact supply_row_8 j
  · exact supply_row_9 j
  · exact supply_row_10 j
  · exact supply_row_11 j
  · exact supply_row_12 j
  · exact supply_row_13 j
  · exact supply_row_14 j
  · exact supply_row_15 j
  · exact supply_row_16 j
  · exact supply_row_17 j
  · exact supply_row_18 j
  · exact supply_row_19 j

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

open MatrixAssembly

/-! Exact rational entries of the memory-six ADMM supply matrix at the lower
endpoint `17/10` by symbolic sparse expansion. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(0, 0)`. -/
theorem supply_0_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (0, 0) =
    literalQ (0, 0) (0, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(0, 1)`. -/
theorem supply_0_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (0, 1) =
    literalQ (0, 0) (0, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(1, 0)`. -/
theorem supply_0_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (1, 0) =
    literalQ (0, 0) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(1, 1)`. -/
theorem supply_0_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (1, 1) =
    literalQ (0, 0) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(2, 0)`. -/
theorem supply_0_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (2, 0) =
    literalQ (0, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(2, 1)`. -/
theorem supply_0_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (2, 1) =
    literalQ (0, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(3, 0)`. -/
theorem supply_0_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (3, 0) =
    literalQ (0, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(3, 1)`. -/
theorem supply_0_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (3, 1) =
    literalQ (0, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(4, 0)`. -/
theorem supply_0_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (4, 0) =
    literalQ (0, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(4, 1)`. -/
theorem supply_0_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (4, 1) =
    literalQ (0, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(5, 0)`. -/
theorem supply_0_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (5, 0) =
    literalQ (0, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(5, 1)`. -/
theorem supply_0_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (5, 1) =
    literalQ (0, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(6, 0)`. -/
theorem supply_0_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (6, 0) =
    literalQ (0, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(6, 1)`. -/
theorem supply_0_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (6, 1) =
    literalQ (0, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(7, 0)`. -/
theorem supply_0_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (7, 0) =
    literalQ (0, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 0)` and column `(7, 1)`. -/
theorem supply_0_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) (7, 1) =
    literalQ (0, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-six certificate, row `(0, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_0 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) j =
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
  · exact supply_0_8
  · exact supply_0_9
  · exact supply_0_10
  · exact supply_0_11
  · exact supply_0_12
  · exact supply_0_13
  · exact supply_0_14
  · exact supply_0_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(0, 0)`. -/
theorem supply_1_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (0, 0) =
    literalQ (0, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_1, lookup_literalQ_1_0] using supply_0_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(0, 1)`. -/
theorem supply_1_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (0, 1) =
    literalQ (0, 1) (0, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(1, 0)`. -/
theorem supply_1_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (1, 0) =
    literalQ (0, 1) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(1, 1)`. -/
theorem supply_1_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (1, 1) =
    literalQ (0, 1) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(2, 0)`. -/
theorem supply_1_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (2, 0) =
    literalQ (0, 1) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(2, 1)`. -/
theorem supply_1_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (2, 1) =
    literalQ (0, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(3, 0)`. -/
theorem supply_1_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (3, 0) =
    literalQ (0, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(3, 1)`. -/
theorem supply_1_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (3, 1) =
    literalQ (0, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(4, 0)`. -/
theorem supply_1_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (4, 0) =
    literalQ (0, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(4, 1)`. -/
theorem supply_1_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (4, 1) =
    literalQ (0, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(5, 0)`. -/
theorem supply_1_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (5, 0) =
    literalQ (0, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(5, 1)`. -/
theorem supply_1_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (5, 1) =
    literalQ (0, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(6, 0)`. -/
theorem supply_1_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (6, 0) =
    literalQ (0, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(6, 1)`. -/
theorem supply_1_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (6, 1) =
    literalQ (0, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(7, 0)`. -/
theorem supply_1_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (7, 0) =
    literalQ (0, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(0, 1)` and column `(7, 1)`. -/
theorem supply_1_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) (7, 1) =
    literalQ (0, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-six certificate, row `(0, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_1 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) j =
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
  · exact supply_1_8
  · exact supply_1_9
  · exact supply_1_10
  · exact supply_1_11
  · exact supply_1_12
  · exact supply_1_13
  · exact supply_1_14
  · exact supply_1_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(0, 0)`. -/
theorem supply_2_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (0, 0) =
    literalQ (1, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_2, lookup_literalQ_2_0] using supply_0_2

/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(0, 1)`. -/
theorem supply_2_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (0, 1) =
    literalQ (1, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_2, lookup_literalQ_2_1] using supply_1_2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(1, 0)`. -/
theorem supply_2_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (1, 0) =
    literalQ (1, 0) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(1, 1)`. -/
theorem supply_2_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (1, 1) =
    literalQ (1, 0) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(2, 0)`. -/
theorem supply_2_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (2, 0) =
    literalQ (1, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(2, 1)`. -/
theorem supply_2_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (2, 1) =
    literalQ (1, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(3, 0)`. -/
theorem supply_2_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (3, 0) =
    literalQ (1, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(3, 1)`. -/
theorem supply_2_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (3, 1) =
    literalQ (1, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(4, 0)`. -/
theorem supply_2_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (4, 0) =
    literalQ (1, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(4, 1)`. -/
theorem supply_2_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (4, 1) =
    literalQ (1, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(5, 0)`. -/
theorem supply_2_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (5, 0) =
    literalQ (1, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(5, 1)`. -/
theorem supply_2_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (5, 1) =
    literalQ (1, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(6, 0)`. -/
theorem supply_2_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (6, 0) =
    literalQ (1, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(6, 1)`. -/
theorem supply_2_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (6, 1) =
    literalQ (1, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(7, 0)`. -/
theorem supply_2_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (7, 0) =
    literalQ (1, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 0)` and column `(7, 1)`. -/
theorem supply_2_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) (7, 1) =
    literalQ (1, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-six certificate, row `(1, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_2 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) j =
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
  · exact supply_2_8
  · exact supply_2_9
  · exact supply_2_10
  · exact supply_2_11
  · exact supply_2_12
  · exact supply_2_13
  · exact supply_2_14
  · exact supply_2_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(0, 0)`. -/
theorem supply_3_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (0, 0) =
    literalQ (1, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_3, lookup_literalQ_3_0] using supply_0_3

/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(0, 1)`. -/
theorem supply_3_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (0, 1) =
    literalQ (1, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_3, lookup_literalQ_3_1] using supply_1_3

/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(1, 0)`. -/
theorem supply_3_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (1, 0) =
    literalQ (1, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_3, lookup_literalQ_3_2] using supply_2_3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(1, 1)`. -/
theorem supply_3_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (1, 1) =
    literalQ (1, 1) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(2, 0)`. -/
theorem supply_3_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (2, 0) =
    literalQ (1, 1) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(2, 1)`. -/
theorem supply_3_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (2, 1) =
    literalQ (1, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(3, 0)`. -/
theorem supply_3_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (3, 0) =
    literalQ (1, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(3, 1)`. -/
theorem supply_3_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (3, 1) =
    literalQ (1, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(4, 0)`. -/
theorem supply_3_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (4, 0) =
    literalQ (1, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(4, 1)`. -/
theorem supply_3_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (4, 1) =
    literalQ (1, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(5, 0)`. -/
theorem supply_3_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (5, 0) =
    literalQ (1, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(5, 1)`. -/
theorem supply_3_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (5, 1) =
    literalQ (1, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(6, 0)`. -/
theorem supply_3_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (6, 0) =
    literalQ (1, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(6, 1)`. -/
theorem supply_3_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (6, 1) =
    literalQ (1, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(7, 0)`. -/
theorem supply_3_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (7, 0) =
    literalQ (1, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(1, 1)` and column `(7, 1)`. -/
theorem supply_3_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) (7, 1) =
    literalQ (1, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-six certificate, row `(1, 1)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_3 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) j =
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
  · exact supply_3_8
  · exact supply_3_9
  · exact supply_3_10
  · exact supply_3_11
  · exact supply_3_12
  · exact supply_3_13
  · exact supply_3_14
  · exact supply_3_15

/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(0, 0)`. -/
theorem supply_4_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (0, 0) =
    literalQ (2, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_4, lookup_literalQ_4_0] using supply_0_4

/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(0, 1)`. -/
theorem supply_4_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (0, 1) =
    literalQ (2, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_4, lookup_literalQ_4_1] using supply_1_4

/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(1, 0)`. -/
theorem supply_4_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (1, 0) =
    literalQ (2, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_4, lookup_literalQ_4_2] using supply_2_4

/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(1, 1)`. -/
theorem supply_4_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (1, 1) =
    literalQ (2, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_4, lookup_literalQ_4_3] using supply_3_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(2, 0)`. -/
theorem supply_4_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (2, 0) =
    literalQ (2, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(2, 1)`. -/
theorem supply_4_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (2, 1) =
    literalQ (2, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(3, 0)`. -/
theorem supply_4_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (3, 0) =
    literalQ (2, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(3, 1)`. -/
theorem supply_4_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (3, 1) =
    literalQ (2, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(4, 0)`. -/
theorem supply_4_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (4, 0) =
    literalQ (2, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(4, 1)`. -/
theorem supply_4_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (4, 1) =
    literalQ (2, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(5, 0)`. -/
theorem supply_4_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (5, 0) =
    literalQ (2, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(5, 1)`. -/
theorem supply_4_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (5, 1) =
    literalQ (2, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(6, 0)`. -/
theorem supply_4_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (6, 0) =
    literalQ (2, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(6, 1)`. -/
theorem supply_4_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (6, 1) =
    literalQ (2, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(7, 0)`. -/
theorem supply_4_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (7, 0) =
    literalQ (2, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 0)` and column `(7, 1)`. -/
theorem supply_4_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) (7, 1) =
    literalQ (2, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-six certificate, row `(2, 0)` of the
reconstructed supply matrix agrees with the literal table at every column. -/
theorem supply_row_4 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) j =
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
  · exact supply_4_8
  · exact supply_4_9
  · exact supply_4_10
  · exact supply_4_11
  · exact supply_4_12
  · exact supply_4_13
  · exact supply_4_14
  · exact supply_4_15

-- The rational entries are evaluated by symmetry and symbolic sparse expansion.

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(0, 0)`. -/
theorem supply_5_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (0, 0) =
    literalQ (2, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_5, lookup_literalQ_5_0] using supply_0_5

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(0, 1)`. -/
theorem supply_5_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (0, 1) =
    literalQ (2, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_5, lookup_literalQ_5_1] using supply_1_5

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(1, 0)`. -/
theorem supply_5_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (1, 0) =
    literalQ (2, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_5, lookup_literalQ_5_2] using supply_2_5

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(1, 1)`. -/
theorem supply_5_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (1, 1) =
    literalQ (2, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_5, lookup_literalQ_5_3] using supply_3_5

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(2, 0)`. -/
theorem supply_5_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (2, 0) =
    literalQ (2, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_5, lookup_literalQ_5_4] using supply_4_5

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(2, 1)`. -/
theorem supply_5_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (2, 1) =
    literalQ (2, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(3, 0)`. -/
theorem supply_5_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (3, 0) =
    literalQ (2, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(3, 1)`. -/
theorem supply_5_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (3, 1) =
    literalQ (2, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(4, 0)`. -/
theorem supply_5_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (4, 0) =
    literalQ (2, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(4, 1)`. -/
theorem supply_5_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (4, 1) =
    literalQ (2, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(5, 0)`. -/
theorem supply_5_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (5, 0) =
    literalQ (2, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(5, 1)`. -/
theorem supply_5_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (5, 1) =
    literalQ (2, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(6, 0)`. -/
theorem supply_5_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (6, 0) =
    literalQ (2, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(6, 1)`. -/
theorem supply_5_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (6, 1) =
    literalQ (2, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(7, 0)`. -/
theorem supply_5_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (7, 0) =
    literalQ (2, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(2, 1)` and column `(7, 1)`. -/
theorem supply_5_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) (7, 1) =
    literalQ (2, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-six certificate, row `(2, 1)` of the
rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_5 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) j =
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
  · exact supply_5_8
  · exact supply_5_9
  · exact supply_5_10
  · exact supply_5_11
  · exact supply_5_12
  · exact supply_5_13
  · exact supply_5_14
  · exact supply_5_15

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(0, 0)`. -/
theorem supply_6_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (0, 0) =
    literalQ (3, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_6, lookup_literalQ_6_0] using supply_0_6

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(0, 1)`. -/
theorem supply_6_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (0, 1) =
    literalQ (3, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_6, lookup_literalQ_6_1] using supply_1_6

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(1, 0)`. -/
theorem supply_6_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (1, 0) =
    literalQ (3, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_6, lookup_literalQ_6_2] using supply_2_6

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(1, 1)`. -/
theorem supply_6_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (1, 1) =
    literalQ (3, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_6, lookup_literalQ_6_3] using supply_3_6

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(2, 0)`. -/
theorem supply_6_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (2, 0) =
    literalQ (3, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_6, lookup_literalQ_6_4] using supply_4_6

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(2, 1)`. -/
theorem supply_6_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (2, 1) =
    literalQ (3, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_6, lookup_literalQ_6_5] using supply_5_6

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(3, 0)`. -/
theorem supply_6_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (3, 0) =
    literalQ (3, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(3, 1)`. -/
theorem supply_6_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (3, 1) =
    literalQ (3, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(4, 0)`. -/
theorem supply_6_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (4, 0) =
    literalQ (3, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(4, 1)`. -/
theorem supply_6_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (4, 1) =
    literalQ (3, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(5, 0)`. -/
theorem supply_6_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (5, 0) =
    literalQ (3, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(5, 1)`. -/
theorem supply_6_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (5, 1) =
    literalQ (3, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(6, 0)`. -/
theorem supply_6_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (6, 0) =
    literalQ (3, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(6, 1)`. -/
theorem supply_6_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (6, 1) =
    literalQ (3, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(7, 0)`. -/
theorem supply_6_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (7, 0) =
    literalQ (3, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 0)` and column `(7, 1)`. -/
theorem supply_6_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) (7, 1) =
    literalQ (3, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-six certificate, row `(3, 0)` of the
rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_6 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) j =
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
  · exact supply_6_8
  · exact supply_6_9
  · exact supply_6_10
  · exact supply_6_11
  · exact supply_6_12
  · exact supply_6_13
  · exact supply_6_14
  · exact supply_6_15

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(0, 0)`. -/
theorem supply_7_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (0, 0) =
    literalQ (3, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_7, lookup_literalQ_7_0] using supply_0_7

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(0, 1)`. -/
theorem supply_7_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (0, 1) =
    literalQ (3, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_7, lookup_literalQ_7_1] using supply_1_7

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(1, 0)`. -/
theorem supply_7_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (1, 0) =
    literalQ (3, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_7, lookup_literalQ_7_2] using supply_2_7

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(1, 1)`. -/
theorem supply_7_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (1, 1) =
    literalQ (3, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_7, lookup_literalQ_7_3] using supply_3_7

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(2, 0)`. -/
theorem supply_7_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (2, 0) =
    literalQ (3, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_7, lookup_literalQ_7_4] using supply_4_7

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(2, 1)`. -/
theorem supply_7_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (2, 1) =
    literalQ (3, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_7, lookup_literalQ_7_5] using supply_5_7

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(3, 0)`. -/
theorem supply_7_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (3, 0) =
    literalQ (3, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_7, lookup_literalQ_7_6] using supply_6_7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(3, 1)`. -/
theorem supply_7_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (3, 1) =
    literalQ (3, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(4, 0)`. -/
theorem supply_7_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (4, 0) =
    literalQ (3, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(4, 1)`. -/
theorem supply_7_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (4, 1) =
    literalQ (3, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(5, 0)`. -/
theorem supply_7_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (5, 0) =
    literalQ (3, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(5, 1)`. -/
theorem supply_7_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (5, 1) =
    literalQ (3, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(6, 0)`. -/
theorem supply_7_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (6, 0) =
    literalQ (3, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(6, 1)`. -/
theorem supply_7_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (6, 1) =
    literalQ (3, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(7, 0)`. -/
theorem supply_7_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (7, 0) =
    literalQ (3, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(3, 1)` and column `(7, 1)`. -/
theorem supply_7_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) (7, 1) =
    literalQ (3, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-six certificate, row `(3, 1)` of the
rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_7 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) j =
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
  · exact supply_7_8
  · exact supply_7_9
  · exact supply_7_10
  · exact supply_7_11
  · exact supply_7_12
  · exact supply_7_13
  · exact supply_7_14
  · exact supply_7_15

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(0, 0)`. -/
theorem supply_8_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (0, 0) =
    literalQ (4, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_8, lookup_literalQ_8_0] using supply_0_8

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(0, 1)`. -/
theorem supply_8_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (0, 1) =
    literalQ (4, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_8, lookup_literalQ_8_1] using supply_1_8

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(1, 0)`. -/
theorem supply_8_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (1, 0) =
    literalQ (4, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_8, lookup_literalQ_8_2] using supply_2_8

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(1, 1)`. -/
theorem supply_8_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (1, 1) =
    literalQ (4, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_8, lookup_literalQ_8_3] using supply_3_8

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(2, 0)`. -/
theorem supply_8_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (2, 0) =
    literalQ (4, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_8, lookup_literalQ_8_4] using supply_4_8

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(2, 1)`. -/
theorem supply_8_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (2, 1) =
    literalQ (4, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_8, lookup_literalQ_8_5] using supply_5_8

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(3, 0)`. -/
theorem supply_8_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (3, 0) =
    literalQ (4, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_8, lookup_literalQ_8_6] using supply_6_8

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(3, 1)`. -/
theorem supply_8_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (3, 1) =
    literalQ (4, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_8, lookup_literalQ_8_7] using supply_7_8

-- These finite rational entries are evaluated by symbolic sparse expansion.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(4, 0)`. -/
theorem supply_8_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (4, 0) =
    literalQ (4, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(4, 1)`. -/
theorem supply_8_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (4, 1) =
    literalQ (4, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(5, 0)`. -/
theorem supply_8_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (5, 0) =
    literalQ (4, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(5, 1)`. -/
theorem supply_8_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (5, 1) =
    literalQ (4, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(6, 0)`. -/
theorem supply_8_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (6, 0) =
    literalQ (4, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(6, 1)`. -/
theorem supply_8_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (6, 1) =
    literalQ (4, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(7, 0)`. -/
theorem supply_8_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (7, 0) =
    literalQ (4, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 0)` and column `(7, 1)`. -/
theorem supply_8_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) (7, 1) =
    literalQ (4, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint of the memory-six certificate, row `(4, 0)` of the
rational supply matrix agrees with the literal table at every column. -/
theorem supply_row_8 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) j =
      literalQ (4, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_8_0
  · exact supply_8_1
  · exact supply_8_2
  · exact supply_8_3
  · exact supply_8_4
  · exact supply_8_5
  · exact supply_8_6
  · exact supply_8_7
  · exact supply_8_8
  · exact supply_8_9
  · exact supply_8_10
  · exact supply_8_11
  · exact supply_8_12
  · exact supply_8_13
  · exact supply_8_14
  · exact supply_8_15

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(0, 0)`. -/
theorem supply_9_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (0, 0) =
    literalQ (4, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_9, lookup_literalQ_9_0] using supply_0_9

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(0, 1)`. -/
theorem supply_9_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (0, 1) =
    literalQ (4, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_9, lookup_literalQ_9_1] using supply_1_9

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(1, 0)`. -/
theorem supply_9_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (1, 0) =
    literalQ (4, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_9, lookup_literalQ_9_2] using supply_2_9

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(1, 1)`. -/
theorem supply_9_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (1, 1) =
    literalQ (4, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_9, lookup_literalQ_9_3] using supply_3_9

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(2, 0)`. -/
theorem supply_9_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (2, 0) =
    literalQ (4, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_9, lookup_literalQ_9_4] using supply_4_9

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(2, 1)`. -/
theorem supply_9_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (2, 1) =
    literalQ (4, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_9, lookup_literalQ_9_5] using supply_5_9

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(3, 0)`. -/
theorem supply_9_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (3, 0) =
    literalQ (4, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_9, lookup_literalQ_9_6] using supply_6_9

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(3, 1)`. -/
theorem supply_9_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (3, 1) =
    literalQ (4, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_9, lookup_literalQ_9_7] using supply_7_9

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(4, 0)`. -/
theorem supply_9_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (4, 0) =
    literalQ (4, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_9, lookup_literalQ_9_8] using supply_8_9

-- The remaining entries are evaluated by symbolic expansion of the factored sparse sums.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(4, 1)`. -/
theorem supply_9_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (4, 1) =
    literalQ (4, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(5, 0)`. -/
theorem supply_9_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (5, 0) =
    literalQ (4, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(5, 1)`. -/
theorem supply_9_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (5, 1) =
    literalQ (4, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(6, 0)`. -/
theorem supply_9_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (6, 0) =
    literalQ (4, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(6, 1)`. -/
theorem supply_9_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (6, 1) =
    literalQ (4, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(7, 0)`. -/
theorem supply_9_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (7, 0) =
    literalQ (4, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and column `(7, 1)`. -/
theorem supply_9_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) (7, 1) =
    literalQ (4, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- The rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(4, 1)` and every column. -/
theorem supply_row_9 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) j =
      literalQ (4, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_9_0
  · exact supply_9_1
  · exact supply_9_2
  · exact supply_9_3
  · exact supply_9_4
  · exact supply_9_5
  · exact supply_9_6
  · exact supply_9_7
  · exact supply_9_8
  · exact supply_9_9
  · exact supply_9_10
  · exact supply_9_11
  · exact supply_9_12
  · exact supply_9_13
  · exact supply_9_14
  · exact supply_9_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(0, 0)`. -/
theorem supply_10_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (0, 0) =
    literalQ (5, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_10, lookup_literalQ_10_0] using supply_0_10

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(0, 1)`. -/
theorem supply_10_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (0, 1) =
    literalQ (5, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_10, lookup_literalQ_10_1] using supply_1_10

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(1, 0)`. -/
theorem supply_10_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (1, 0) =
    literalQ (5, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_10, lookup_literalQ_10_2] using supply_2_10

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(1, 1)`. -/
theorem supply_10_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (1, 1) =
    literalQ (5, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_10, lookup_literalQ_10_3] using supply_3_10

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(2, 0)`. -/
theorem supply_10_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (2, 0) =
    literalQ (5, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_10, lookup_literalQ_10_4] using supply_4_10

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(2, 1)`. -/
theorem supply_10_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (2, 1) =
    literalQ (5, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_10, lookup_literalQ_10_5] using supply_5_10

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(3, 0)`. -/
theorem supply_10_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (3, 0) =
    literalQ (5, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_10, lookup_literalQ_10_6] using supply_6_10

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(3, 1)`. -/
theorem supply_10_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (3, 1) =
    literalQ (5, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_10, lookup_literalQ_10_7] using supply_7_10

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(4, 0)`. -/
theorem supply_10_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (4, 0) =
    literalQ (5, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_10, lookup_literalQ_10_8] using supply_8_10

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(4, 1)`. -/
theorem supply_10_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (4, 1) =
    literalQ (5, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_10, lookup_literalQ_10_9] using supply_9_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(5, 0)`. -/
theorem supply_10_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (5, 0) =
    literalQ (5, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(5, 1)`. -/
theorem supply_10_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (5, 1) =
    literalQ (5, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(6, 0)`. -/
theorem supply_10_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (6, 0) =
    literalQ (5, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(6, 1)`. -/
theorem supply_10_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (6, 1) =
    literalQ (5, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(7, 0)`. -/
theorem supply_10_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (7, 0) =
    literalQ (5, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and column `(7, 1)`. -/
theorem supply_10_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) (7, 1) =
    literalQ (5, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 0)` and every column. -/
theorem supply_row_10 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) j =
      literalQ (5, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_10_0
  · exact supply_10_1
  · exact supply_10_2
  · exact supply_10_3
  · exact supply_10_4
  · exact supply_10_5
  · exact supply_10_6
  · exact supply_10_7
  · exact supply_10_8
  · exact supply_10_9
  · exact supply_10_10
  · exact supply_10_11
  · exact supply_10_12
  · exact supply_10_13
  · exact supply_10_14
  · exact supply_10_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(0, 0)`. -/
theorem supply_11_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (0, 0) =
    literalQ (5, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_11, lookup_literalQ_11_0] using supply_0_11

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(0, 1)`. -/
theorem supply_11_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (0, 1) =
    literalQ (5, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_11, lookup_literalQ_11_1] using supply_1_11

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(1, 0)`. -/
theorem supply_11_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (1, 0) =
    literalQ (5, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_11, lookup_literalQ_11_2] using supply_2_11

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(1, 1)`. -/
theorem supply_11_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (1, 1) =
    literalQ (5, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_11, lookup_literalQ_11_3] using supply_3_11

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(2, 0)`. -/
theorem supply_11_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (2, 0) =
    literalQ (5, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_11, lookup_literalQ_11_4] using supply_4_11

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(2, 1)`. -/
theorem supply_11_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (2, 1) =
    literalQ (5, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_11, lookup_literalQ_11_5] using supply_5_11

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(3, 0)`. -/
theorem supply_11_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (3, 0) =
    literalQ (5, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_11, lookup_literalQ_11_6] using supply_6_11

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(3, 1)`. -/
theorem supply_11_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (3, 1) =
    literalQ (5, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_11, lookup_literalQ_11_7] using supply_7_11

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(4, 0)`. -/
theorem supply_11_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (4, 0) =
    literalQ (5, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_11, lookup_literalQ_11_8] using supply_8_11

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(4, 1)`. -/
theorem supply_11_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (4, 1) =
    literalQ (5, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_11, lookup_literalQ_11_9] using supply_9_11

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(5, 0)`. -/
theorem supply_11_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (5, 0) =
    literalQ (5, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_11, lookup_literalQ_11_10] using supply_10_11

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(5, 1)`. -/
theorem supply_11_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (5, 1) =
    literalQ (5, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(6, 0)`. -/
theorem supply_11_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (6, 0) =
    literalQ (5, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(6, 1)`. -/
theorem supply_11_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (6, 1) =
    literalQ (5, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(7, 0)`. -/
theorem supply_11_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (7, 0) =
    literalQ (5, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and column `(7, 1)`. -/
theorem supply_11_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) (7, 1) =
    literalQ (5, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(5, 1)` and every column. -/
theorem supply_row_11 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) j =
      literalQ (5, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_11_0
  · exact supply_11_1
  · exact supply_11_2
  · exact supply_11_3
  · exact supply_11_4
  · exact supply_11_5
  · exact supply_11_6
  · exact supply_11_7
  · exact supply_11_8
  · exact supply_11_9
  · exact supply_11_10
  · exact supply_11_11
  · exact supply_11_12
  · exact supply_11_13
  · exact supply_11_14
  · exact supply_11_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(0, 0)`. -/
theorem supply_12_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (0, 0) =
    literalQ (6, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_12, lookup_literalQ_12_0] using supply_0_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(0, 1)`. -/
theorem supply_12_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (0, 1) =
    literalQ (6, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_12, lookup_literalQ_12_1] using supply_1_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(1, 0)`. -/
theorem supply_12_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (1, 0) =
    literalQ (6, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_12, lookup_literalQ_12_2] using supply_2_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(1, 1)`. -/
theorem supply_12_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (1, 1) =
    literalQ (6, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_12, lookup_literalQ_12_3] using supply_3_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(2, 0)`. -/
theorem supply_12_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (2, 0) =
    literalQ (6, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_12, lookup_literalQ_12_4] using supply_4_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(2, 1)`. -/
theorem supply_12_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (2, 1) =
    literalQ (6, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_12, lookup_literalQ_12_5] using supply_5_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(3, 0)`. -/
theorem supply_12_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (3, 0) =
    literalQ (6, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_12, lookup_literalQ_12_6] using supply_6_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(3, 1)`. -/
theorem supply_12_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (3, 1) =
    literalQ (6, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_12, lookup_literalQ_12_7] using supply_7_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(4, 0)`. -/
theorem supply_12_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (4, 0) =
    literalQ (6, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_12, lookup_literalQ_12_8] using supply_8_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(4, 1)`. -/
theorem supply_12_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (4, 1) =
    literalQ (6, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_12, lookup_literalQ_12_9] using supply_9_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(5, 0)`. -/
theorem supply_12_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (5, 0) =
    literalQ (6, 0) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_12, lookup_literalQ_12_10] using supply_10_12

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(5, 1)`. -/
theorem supply_12_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (5, 1) =
    literalQ (6, 0) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_12, lookup_literalQ_12_11] using supply_11_12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(6, 0)`.
The entry is evaluated by symbolic sparse expansion. -/
theorem supply_12_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (6, 0) =
    literalQ (6, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(6, 1)`.
The entry is evaluated by symbolic sparse expansion. -/
theorem supply_12_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (6, 1) =
    literalQ (6, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(7, 0)`.
The entry is evaluated by symbolic sparse expansion. -/
theorem supply_12_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (7, 0) =
    literalQ (6, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and column `(7, 1)`.
The entry is evaluated by symbolic sparse expansion. -/
theorem supply_12_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) (7, 1) =
    literalQ (6, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 0)` and every column. -/
theorem supply_row_12 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) j =
      literalQ (6, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_12_0
  · exact supply_12_1
  · exact supply_12_2
  · exact supply_12_3
  · exact supply_12_4
  · exact supply_12_5
  · exact supply_12_6
  · exact supply_12_7
  · exact supply_12_8
  · exact supply_12_9
  · exact supply_12_10
  · exact supply_12_11
  · exact supply_12_12
  · exact supply_12_13
  · exact supply_12_14
  · exact supply_12_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(0, 0)`. -/
theorem supply_13_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (0, 0) =
    literalQ (6, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_13, lookup_literalQ_13_0] using supply_0_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(0, 1)`. -/
theorem supply_13_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (0, 1) =
    literalQ (6, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_13, lookup_literalQ_13_1] using supply_1_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(1, 0)`. -/
theorem supply_13_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (1, 0) =
    literalQ (6, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_13, lookup_literalQ_13_2] using supply_2_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(1, 1)`. -/
theorem supply_13_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (1, 1) =
    literalQ (6, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_13, lookup_literalQ_13_3] using supply_3_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(2, 0)`. -/
theorem supply_13_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (2, 0) =
    literalQ (6, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_13, lookup_literalQ_13_4] using supply_4_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(2, 1)`. -/
theorem supply_13_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (2, 1) =
    literalQ (6, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_13, lookup_literalQ_13_5] using supply_5_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(3, 0)`. -/
theorem supply_13_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (3, 0) =
    literalQ (6, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_13, lookup_literalQ_13_6] using supply_6_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(3, 1)`. -/
theorem supply_13_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (3, 1) =
    literalQ (6, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_13, lookup_literalQ_13_7] using supply_7_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(4, 0)`. -/
theorem supply_13_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (4, 0) =
    literalQ (6, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_13, lookup_literalQ_13_8] using supply_8_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(4, 1)`. -/
theorem supply_13_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (4, 1) =
    literalQ (6, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_13, lookup_literalQ_13_9] using supply_9_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(5, 0)`. -/
theorem supply_13_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (5, 0) =
    literalQ (6, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_13, lookup_literalQ_13_10] using supply_10_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(5, 1)`. -/
theorem supply_13_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (5, 1) =
    literalQ (6, 1) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_13, lookup_literalQ_13_11] using supply_11_13

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(6, 0)`. -/
theorem supply_13_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (6, 0) =
    literalQ (6, 1) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_13, lookup_literalQ_13_12] using supply_12_13

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(6, 1)`.
The entry is evaluated by symbolic sparse expansion. -/
theorem supply_13_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (6, 1) =
    literalQ (6, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(7, 0)`.
The entry is evaluated by symbolic sparse expansion. -/
theorem supply_13_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (7, 0) =
    literalQ (6, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and column `(7, 1)`.
The entry is evaluated by symbolic sparse expansion. -/
theorem supply_13_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) (7, 1) =
    literalQ (6, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(6, 1)` and every column. -/
theorem supply_row_13 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) j =
      literalQ (6, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_13_0
  · exact supply_13_1
  · exact supply_13_2
  · exact supply_13_3
  · exact supply_13_4
  · exact supply_13_5
  · exact supply_13_6
  · exact supply_13_7
  · exact supply_13_8
  · exact supply_13_9
  · exact supply_13_10
  · exact supply_13_11
  · exact supply_13_12
  · exact supply_13_13
  · exact supply_13_14
  · exact supply_13_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(0, 0)`. -/
theorem supply_14_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (0, 0) =
    literalQ (7, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_14, lookup_literalQ_14_0] using supply_0_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(0, 1)`. -/
theorem supply_14_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (0, 1) =
    literalQ (7, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_14, lookup_literalQ_14_1] using supply_1_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(1, 0)`. -/
theorem supply_14_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (1, 0) =
    literalQ (7, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_14, lookup_literalQ_14_2] using supply_2_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(1, 1)`. -/
theorem supply_14_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (1, 1) =
    literalQ (7, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_14, lookup_literalQ_14_3] using supply_3_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(2, 0)`. -/
theorem supply_14_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (2, 0) =
    literalQ (7, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_14, lookup_literalQ_14_4] using supply_4_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(2, 1)`. -/
theorem supply_14_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (2, 1) =
    literalQ (7, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_14, lookup_literalQ_14_5] using supply_5_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(3, 0)`. -/
theorem supply_14_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (3, 0) =
    literalQ (7, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_14, lookup_literalQ_14_6] using supply_6_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(3, 1)`. -/
theorem supply_14_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (3, 1) =
    literalQ (7, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_14, lookup_literalQ_14_7] using supply_7_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(4, 0)`. -/
theorem supply_14_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (4, 0) =
    literalQ (7, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_14, lookup_literalQ_14_8] using supply_8_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(4, 1)`. -/
theorem supply_14_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (4, 1) =
    literalQ (7, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_14, lookup_literalQ_14_9] using supply_9_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(5, 0)`. -/
theorem supply_14_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (5, 0) =
    literalQ (7, 0) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_14, lookup_literalQ_14_10] using supply_10_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(5, 1)`. -/
theorem supply_14_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (5, 1) =
    literalQ (7, 0) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_14, lookup_literalQ_14_11] using supply_11_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(6, 0)`. -/
theorem supply_14_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (6, 0) =
    literalQ (7, 0) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_14, lookup_literalQ_14_12] using supply_12_14

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(6, 1)`. -/
theorem supply_14_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (6, 1) =
    literalQ (7, 0) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_14, lookup_literalQ_14_13] using supply_13_14

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(7, 0)`.
The entry is evaluated by symbolic sparse expansion. -/
theorem supply_14_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (7, 0) =
    literalQ (7, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and column `(7, 1)`.
The entry is evaluated by symbolic sparse expansion. -/
theorem supply_14_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) (7, 1) =
    literalQ (7, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 0)` and every column. -/
theorem supply_row_14 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) j =
      literalQ (7, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_14_0
  · exact supply_14_1
  · exact supply_14_2
  · exact supply_14_3
  · exact supply_14_4
  · exact supply_14_5
  · exact supply_14_6
  · exact supply_14_7
  · exact supply_14_8
  · exact supply_14_9
  · exact supply_14_10
  · exact supply_14_11
  · exact supply_14_12
  · exact supply_14_13
  · exact supply_14_14
  · exact supply_14_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(0, 0)`. -/
theorem supply_15_0 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (0, 0) =
    literalQ (7, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_15, lookup_literalQ_15_0] using supply_0_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(0, 1)`. -/
theorem supply_15_1 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (0, 1) =
    literalQ (7, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_15, lookup_literalQ_15_1] using supply_1_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(1, 0)`. -/
theorem supply_15_2 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (1, 0) =
    literalQ (7, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_15, lookup_literalQ_15_2] using supply_2_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(1, 1)`. -/
theorem supply_15_3 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (1, 1) =
    literalQ (7, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_15, lookup_literalQ_15_3] using supply_3_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(2, 0)`. -/
theorem supply_15_4 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (2, 0) =
    literalQ (7, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_15, lookup_literalQ_15_4] using supply_4_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(2, 1)`. -/
theorem supply_15_5 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (2, 1) =
    literalQ (7, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_15, lookup_literalQ_15_5] using supply_5_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(3, 0)`. -/
theorem supply_15_6 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (3, 0) =
    literalQ (7, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_15, lookup_literalQ_15_6] using supply_6_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(3, 1)`. -/
theorem supply_15_7 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (3, 1) =
    literalQ (7, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_15, lookup_literalQ_15_7] using supply_7_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(4, 0)`. -/
theorem supply_15_8 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (4, 0) =
    literalQ (7, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_15, lookup_literalQ_15_8] using supply_8_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(4, 1)`. -/
theorem supply_15_9 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (4, 1) =
    literalQ (7, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_15, lookup_literalQ_15_9] using supply_9_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(5, 0)`. -/
theorem supply_15_10 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (5, 0) =
    literalQ (7, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_15, lookup_literalQ_15_10] using supply_10_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(5, 1)`. -/
theorem supply_15_11 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (5, 1) =
    literalQ (7, 1) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_15, lookup_literalQ_15_11] using supply_11_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(6, 0)`. -/
theorem supply_15_12 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (6, 0) =
    literalQ (7, 1) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_15, lookup_literalQ_15_12] using supply_12_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(6, 1)`. -/
theorem supply_15_13 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (6, 1) =
    literalQ (7, 1) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_15, lookup_literalQ_15_13] using supply_13_15

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(7, 0)`. -/
theorem supply_15_14 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (7, 0) =
    literalQ (7, 1) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_15, lookup_literalQ_15_14] using supply_14_15

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` and column `(7, 1)`.
The exact rational entry is evaluated by symbolic sparse expansion. -/
theorem supply_15_15 : supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) (7, 1) =
    literalQ (7, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- The reconstructed rational supply matrix at the lower endpoint of the memory-six
certificate agrees with the literal table at row `(7, 1)` for every column `j : Fin 8 × Fin 2`. -/
theorem supply_row_15 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) j =
      literalQ (7, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_15_0
  · exact supply_15_1
  · exact supply_15_2
  · exact supply_15_3
  · exact supply_15_4
  · exact supply_15_5
  · exact supply_15_6
  · exact supply_15_7
  · exact supply_15_8
  · exact supply_15_9
  · exact supply_15_10
  · exact supply_15_11
  · exact supply_15_12
  · exact supply_15_13
  · exact supply_15_14
  · exact supply_15_15

/-- At the lower endpoint `17/10` of the memory-six certificate, every entry of the
exact rational supply table agrees with the matrix reconstructed from the supply quadratic form. -/
theorem supplyMatrix_eq_literalQ :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) = literalQ := by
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
  · exact supply_row_8 j
  · exact supply_row_9 j
  · exact supply_row_10 j
  · exact supply_row_11 j
  · exact supply_row_12 j
  · exact supply_row_13 j
  · exact supply_row_14 j
  · exact supply_row_15 j

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

open MatrixAssembly

/-! Exact rational supply entries at the lower endpoint `187/100` by symbolic sparse expansion. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(0, 0)`. -/
theorem supply_0_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (0, 0) =
    literalQ (0, 0) (0, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(0, 1)`. -/
theorem supply_0_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (0, 1) =
    literalQ (0, 0) (0, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(1, 0)`. -/
theorem supply_0_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (1, 0) =
    literalQ (0, 0) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(1, 1)`. -/
theorem supply_0_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (1, 1) =
    literalQ (0, 0) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(2, 0)`. -/
theorem supply_0_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (2, 0) =
    literalQ (0, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(2, 1)`. -/
theorem supply_0_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (2, 1) =
    literalQ (0, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(3, 0)`. -/
theorem supply_0_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (3, 0) =
    literalQ (0, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(3, 1)`. -/
theorem supply_0_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (3, 1) =
    literalQ (0, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(4, 0)`. -/
theorem supply_0_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (4, 0) =
    literalQ (0, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(4, 1)`. -/
theorem supply_0_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (4, 1) =
    literalQ (0, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(5, 0)`. -/
theorem supply_0_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (5, 0) =
    literalQ (0, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(5, 1)`. -/
theorem supply_0_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (5, 1) =
    literalQ (0, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(6, 0)`. -/
theorem supply_0_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (6, 0) =
    literalQ (0, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(6, 1)`. -/
theorem supply_0_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (6, 1) =
    literalQ (0, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(7, 0)`. -/
theorem supply_0_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (7, 0) =
    literalQ (0, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(7, 1)`. -/
theorem supply_0_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (7, 1) =
    literalQ (0, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(8, 0)`. -/
theorem supply_0_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (8, 0) =
    literalQ (0, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(8, 1)`. -/
theorem supply_0_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (8, 1) =
    literalQ (0, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(9, 0)`. -/
theorem supply_0_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (9, 0) =
    literalQ (0, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and column `(9, 1)`. -/
theorem supply_0_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) (9, 1) =
    literalQ (0, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 0)` and every paired column `j`. -/
theorem supply_row_0 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) j =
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
  · exact supply_0_8
  · exact supply_0_9
  · exact supply_0_10
  · exact supply_0_11
  · exact supply_0_12
  · exact supply_0_13
  · exact supply_0_14
  · exact supply_0_15
  · exact supply_0_16
  · exact supply_0_17
  · exact supply_0_18
  · exact supply_0_19

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(0, 0)`. -/
theorem supply_1_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (0, 0) =
    literalQ (0, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_1, lookup_literalQ_1_0] using supply_0_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(0, 1)`. -/
theorem supply_1_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (0, 1) =
    literalQ (0, 1) (0, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(1, 0)`. -/
theorem supply_1_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (1, 0) =
    literalQ (0, 1) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(1, 1)`. -/
theorem supply_1_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (1, 1) =
    literalQ (0, 1) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(2, 0)`. -/
theorem supply_1_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (2, 0) =
    literalQ (0, 1) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(2, 1)`. -/
theorem supply_1_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (2, 1) =
    literalQ (0, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(3, 0)`. -/
theorem supply_1_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (3, 0) =
    literalQ (0, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(3, 1)`. -/
theorem supply_1_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (3, 1) =
    literalQ (0, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(4, 0)`. -/
theorem supply_1_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (4, 0) =
    literalQ (0, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(4, 1)`. -/
theorem supply_1_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (4, 1) =
    literalQ (0, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(5, 0)`. -/
theorem supply_1_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (5, 0) =
    literalQ (0, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(5, 1)`. -/
theorem supply_1_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (5, 1) =
    literalQ (0, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(6, 0)`. -/
theorem supply_1_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (6, 0) =
    literalQ (0, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(6, 1)`. -/
theorem supply_1_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (6, 1) =
    literalQ (0, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(7, 0)`. -/
theorem supply_1_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (7, 0) =
    literalQ (0, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(7, 1)`. -/
theorem supply_1_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (7, 1) =
    literalQ (0, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(8, 0)`. -/
theorem supply_1_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (8, 0) =
    literalQ (0, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(8, 1)`. -/
theorem supply_1_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (8, 1) =
    literalQ (0, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(9, 0)`. -/
theorem supply_1_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (9, 0) =
    literalQ (0, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and column `(9, 1)`. -/
theorem supply_1_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) (9, 1) =
    literalQ (0, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(0, 1)` and every paired column `j`. -/
theorem supply_row_1 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) j =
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
  · exact supply_1_8
  · exact supply_1_9
  · exact supply_1_10
  · exact supply_1_11
  · exact supply_1_12
  · exact supply_1_13
  · exact supply_1_14
  · exact supply_1_15
  · exact supply_1_16
  · exact supply_1_17
  · exact supply_1_18
  · exact supply_1_19

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(0, 0)`. -/
theorem supply_2_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (0, 0) =
    literalQ (1, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_2, lookup_literalQ_2_0] using supply_0_2

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(0, 1)`. -/
theorem supply_2_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (0, 1) =
    literalQ (1, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_2, lookup_literalQ_2_1] using supply_1_2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(1, 0)`. -/
theorem supply_2_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (1, 0) =
    literalQ (1, 0) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(1, 1)`. -/
theorem supply_2_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (1, 1) =
    literalQ (1, 0) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(2, 0)`. -/
theorem supply_2_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (2, 0) =
    literalQ (1, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(2, 1)`. -/
theorem supply_2_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (2, 1) =
    literalQ (1, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(3, 0)`. -/
theorem supply_2_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (3, 0) =
    literalQ (1, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(3, 1)`. -/
theorem supply_2_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (3, 1) =
    literalQ (1, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(4, 0)`. -/
theorem supply_2_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (4, 0) =
    literalQ (1, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(4, 1)`. -/
theorem supply_2_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (4, 1) =
    literalQ (1, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(5, 0)`. -/
theorem supply_2_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (5, 0) =
    literalQ (1, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(5, 1)`. -/
theorem supply_2_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (5, 1) =
    literalQ (1, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(6, 0)`. -/
theorem supply_2_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (6, 0) =
    literalQ (1, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(6, 1)`. -/
theorem supply_2_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (6, 1) =
    literalQ (1, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(7, 0)`. -/
theorem supply_2_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (7, 0) =
    literalQ (1, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(7, 1)`. -/
theorem supply_2_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (7, 1) =
    literalQ (1, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(8, 0)`. -/
theorem supply_2_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (8, 0) =
    literalQ (1, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(8, 1)`. -/
theorem supply_2_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (8, 1) =
    literalQ (1, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(9, 0)`. -/
theorem supply_2_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (9, 0) =
    literalQ (1, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and column `(9, 1)`. -/
theorem supply_2_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) (9, 1) =
    literalQ (1, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 0)` and every paired column `j`. -/
theorem supply_row_2 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) j =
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
  · exact supply_2_8
  · exact supply_2_9
  · exact supply_2_10
  · exact supply_2_11
  · exact supply_2_12
  · exact supply_2_13
  · exact supply_2_14
  · exact supply_2_15
  · exact supply_2_16
  · exact supply_2_17
  · exact supply_2_18
  · exact supply_2_19

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(0, 0)`. -/
theorem supply_3_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (0, 0) =
    literalQ (1, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_3, lookup_literalQ_3_0] using supply_0_3

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(0, 1)`. -/
theorem supply_3_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (0, 1) =
    literalQ (1, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_3, lookup_literalQ_3_1] using supply_1_3

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(1, 0)`. -/
theorem supply_3_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (1, 0) =
    literalQ (1, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_3, lookup_literalQ_3_2] using supply_2_3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(1, 1)`. -/
theorem supply_3_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (1, 1) =
    literalQ (1, 1) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(2, 0)`. -/
theorem supply_3_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (2, 0) =
    literalQ (1, 1) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(2, 1)`. -/
theorem supply_3_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (2, 1) =
    literalQ (1, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(3, 0)`. -/
theorem supply_3_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (3, 0) =
    literalQ (1, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(3, 1)`. -/
theorem supply_3_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (3, 1) =
    literalQ (1, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(4, 0)`. -/
theorem supply_3_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (4, 0) =
    literalQ (1, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(4, 1)`. -/
theorem supply_3_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (4, 1) =
    literalQ (1, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(5, 0)`. -/
theorem supply_3_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (5, 0) =
    literalQ (1, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(5, 1)`. -/
theorem supply_3_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (5, 1) =
    literalQ (1, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(6, 0)`. -/
theorem supply_3_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (6, 0) =
    literalQ (1, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(6, 1)`. -/
theorem supply_3_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (6, 1) =
    literalQ (1, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(7, 0)`. -/
theorem supply_3_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (7, 0) =
    literalQ (1, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(7, 1)`. -/
theorem supply_3_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (7, 1) =
    literalQ (1, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(8, 0)`. -/
theorem supply_3_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (8, 0) =
    literalQ (1, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(8, 1)`. -/
theorem supply_3_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (8, 1) =
    literalQ (1, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(9, 0)`. -/
theorem supply_3_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (9, 0) =
    literalQ (1, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and column `(9, 1)`. -/
theorem supply_3_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) (9, 1) =
    literalQ (1, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(1, 1)` and every paired column `j`. -/
theorem supply_row_3 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) j =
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
  · exact supply_3_8
  · exact supply_3_9
  · exact supply_3_10
  · exact supply_3_11
  · exact supply_3_12
  · exact supply_3_13
  · exact supply_3_14
  · exact supply_3_15
  · exact supply_3_16
  · exact supply_3_17
  · exact supply_3_18
  · exact supply_3_19

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(0, 0)`. -/
theorem supply_4_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (0, 0) =
    literalQ (2, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_4, lookup_literalQ_4_0] using supply_0_4

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(0, 1)`. -/
theorem supply_4_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (0, 1) =
    literalQ (2, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_4, lookup_literalQ_4_1] using supply_1_4

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(1, 0)`. -/
theorem supply_4_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (1, 0) =
    literalQ (2, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_4, lookup_literalQ_4_2] using supply_2_4

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(1, 1)`. -/
theorem supply_4_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (1, 1) =
    literalQ (2, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_4, lookup_literalQ_4_3] using supply_3_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(2, 0)`. -/
theorem supply_4_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (2, 0) =
    literalQ (2, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(2, 1)`. -/
theorem supply_4_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (2, 1) =
    literalQ (2, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(3, 0)`. -/
theorem supply_4_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (3, 0) =
    literalQ (2, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(3, 1)`. -/
theorem supply_4_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (3, 1) =
    literalQ (2, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(4, 0)`. -/
theorem supply_4_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (4, 0) =
    literalQ (2, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(4, 1)`. -/
theorem supply_4_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (4, 1) =
    literalQ (2, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(5, 0)`. -/
theorem supply_4_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (5, 0) =
    literalQ (2, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(5, 1)`. -/
theorem supply_4_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (5, 1) =
    literalQ (2, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(6, 0)`. -/
theorem supply_4_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (6, 0) =
    literalQ (2, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(6, 1)`. -/
theorem supply_4_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (6, 1) =
    literalQ (2, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(7, 0)`. -/
theorem supply_4_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (7, 0) =
    literalQ (2, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(7, 1)`. -/
theorem supply_4_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (7, 1) =
    literalQ (2, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(8, 0)`. -/
theorem supply_4_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (8, 0) =
    literalQ (2, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(8, 1)`. -/
theorem supply_4_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (8, 1) =
    literalQ (2, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(9, 0)`. -/
theorem supply_4_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (9, 0) =
    literalQ (2, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and column `(9, 1)`. -/
theorem supply_4_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) (9, 1) =
    literalQ (2, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 0)` and every paired column `j`. -/
theorem supply_row_4 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) j =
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
  · exact supply_4_8
  · exact supply_4_9
  · exact supply_4_10
  · exact supply_4_11
  · exact supply_4_12
  · exact supply_4_13
  · exact supply_4_14
  · exact supply_4_15
  · exact supply_4_16
  · exact supply_4_17
  · exact supply_4_18
  · exact supply_4_19

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(0, 0)`. -/
theorem supply_5_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (0, 0) =
    literalQ (2, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_5, lookup_literalQ_5_0] using supply_0_5

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(0, 1)`. -/
theorem supply_5_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (0, 1) =
    literalQ (2, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_5, lookup_literalQ_5_1] using supply_1_5

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(1, 0)`. -/
theorem supply_5_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (1, 0) =
    literalQ (2, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_5, lookup_literalQ_5_2] using supply_2_5

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(1, 1)`. -/
theorem supply_5_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (1, 1) =
    literalQ (2, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_5, lookup_literalQ_5_3] using supply_3_5

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(2, 0)`. -/
theorem supply_5_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (2, 0) =
    literalQ (2, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_5, lookup_literalQ_5_4] using supply_4_5

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(2, 1)`. -/
theorem supply_5_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (2, 1) =
    literalQ (2, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(3, 0)`. -/
theorem supply_5_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (3, 0) =
    literalQ (2, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(3, 1)`. -/
theorem supply_5_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (3, 1) =
    literalQ (2, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(4, 0)`. -/
theorem supply_5_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (4, 0) =
    literalQ (2, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(4, 1)`. -/
theorem supply_5_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (4, 1) =
    literalQ (2, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(5, 0)`. -/
theorem supply_5_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (5, 0) =
    literalQ (2, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(5, 1)`. -/
theorem supply_5_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (5, 1) =
    literalQ (2, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(6, 0)`. -/
theorem supply_5_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (6, 0) =
    literalQ (2, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(6, 1)`. -/
theorem supply_5_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (6, 1) =
    literalQ (2, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(7, 0)`. -/
theorem supply_5_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (7, 0) =
    literalQ (2, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(7, 1)`. -/
theorem supply_5_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (7, 1) =
    literalQ (2, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(8, 0)`. -/
theorem supply_5_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (8, 0) =
    literalQ (2, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(8, 1)`. -/
theorem supply_5_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (8, 1) =
    literalQ (2, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(9, 0)`. -/
theorem supply_5_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (9, 0) =
    literalQ (2, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and column `(9, 1)`. -/
theorem supply_5_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) (9, 1) =
    literalQ (2, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(2, 1)` and every paired column `j`. -/
theorem supply_row_5 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) j =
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
  · exact supply_5_8
  · exact supply_5_9
  · exact supply_5_10
  · exact supply_5_11
  · exact supply_5_12
  · exact supply_5_13
  · exact supply_5_14
  · exact supply_5_15
  · exact supply_5_16
  · exact supply_5_17
  · exact supply_5_18
  · exact supply_5_19

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(0, 0)`. -/
theorem supply_6_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (0, 0) =
    literalQ (3, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_6, lookup_literalQ_6_0] using supply_0_6

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(0, 1)`. -/
theorem supply_6_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (0, 1) =
    literalQ (3, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_6, lookup_literalQ_6_1] using supply_1_6

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(1, 0)`. -/
theorem supply_6_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (1, 0) =
    literalQ (3, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_6, lookup_literalQ_6_2] using supply_2_6

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(1, 1)`. -/
theorem supply_6_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (1, 1) =
    literalQ (3, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_6, lookup_literalQ_6_3] using supply_3_6

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(2, 0)`. -/
theorem supply_6_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (2, 0) =
    literalQ (3, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_6, lookup_literalQ_6_4] using supply_4_6

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(2, 1)`. -/
theorem supply_6_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (2, 1) =
    literalQ (3, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_6, lookup_literalQ_6_5] using supply_5_6

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(3, 0)`. -/
theorem supply_6_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (3, 0) =
    literalQ (3, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(3, 1)`. -/
theorem supply_6_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (3, 1) =
    literalQ (3, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(4, 0)`. -/
theorem supply_6_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (4, 0) =
    literalQ (3, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(4, 1)`. -/
theorem supply_6_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (4, 1) =
    literalQ (3, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(5, 0)`. -/
theorem supply_6_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (5, 0) =
    literalQ (3, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(5, 1)`. -/
theorem supply_6_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (5, 1) =
    literalQ (3, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(6, 0)`. -/
theorem supply_6_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (6, 0) =
    literalQ (3, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(6, 1)`. -/
theorem supply_6_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (6, 1) =
    literalQ (3, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(7, 0)`. -/
theorem supply_6_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (7, 0) =
    literalQ (3, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(7, 1)`. -/
theorem supply_6_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (7, 1) =
    literalQ (3, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(8, 0)`. -/
theorem supply_6_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (8, 0) =
    literalQ (3, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(8, 1)`. -/
theorem supply_6_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (8, 1) =
    literalQ (3, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(9, 0)`. -/
theorem supply_6_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (9, 0) =
    literalQ (3, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and column `(9, 1)`. -/
theorem supply_6_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) (9, 1) =
    literalQ (3, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 0)` and every paired column `j`. -/
theorem supply_row_6 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) j =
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
  · exact supply_6_8
  · exact supply_6_9
  · exact supply_6_10
  · exact supply_6_11
  · exact supply_6_12
  · exact supply_6_13
  · exact supply_6_14
  · exact supply_6_15
  · exact supply_6_16
  · exact supply_6_17
  · exact supply_6_18
  · exact supply_6_19

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(0, 0)`. -/
theorem supply_7_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (0, 0) =
    literalQ (3, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_7, lookup_literalQ_7_0] using supply_0_7

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(0, 1)`. -/
theorem supply_7_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (0, 1) =
    literalQ (3, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_7, lookup_literalQ_7_1] using supply_1_7

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(1, 0)`. -/
theorem supply_7_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (1, 0) =
    literalQ (3, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_7, lookup_literalQ_7_2] using supply_2_7

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(1, 1)`. -/
theorem supply_7_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (1, 1) =
    literalQ (3, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_7, lookup_literalQ_7_3] using supply_3_7

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(2, 0)`. -/
theorem supply_7_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (2, 0) =
    literalQ (3, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_7, lookup_literalQ_7_4] using supply_4_7

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(2, 1)`. -/
theorem supply_7_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (2, 1) =
    literalQ (3, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_7, lookup_literalQ_7_5] using supply_5_7

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(3, 0)`. -/
theorem supply_7_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (3, 0) =
    literalQ (3, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_7, lookup_literalQ_7_6] using supply_6_7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(3, 1)`. -/
theorem supply_7_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (3, 1) =
    literalQ (3, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(4, 0)`. -/
theorem supply_7_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (4, 0) =
    literalQ (3, 1) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(4, 1)`. -/
theorem supply_7_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (4, 1) =
    literalQ (3, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(5, 0)`. -/
theorem supply_7_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (5, 0) =
    literalQ (3, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(5, 1)`. -/
theorem supply_7_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (5, 1) =
    literalQ (3, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(6, 0)`. -/
theorem supply_7_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (6, 0) =
    literalQ (3, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(6, 1)`. -/
theorem supply_7_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (6, 1) =
    literalQ (3, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(7, 0)`. -/
theorem supply_7_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (7, 0) =
    literalQ (3, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(7, 1)`. -/
theorem supply_7_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (7, 1) =
    literalQ (3, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(8, 0)`. -/
theorem supply_7_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (8, 0) =
    literalQ (3, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(8, 1)`. -/
theorem supply_7_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (8, 1) =
    literalQ (3, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(9, 0)`. -/
theorem supply_7_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (9, 0) =
    literalQ (3, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and column `(9, 1)`. -/
theorem supply_7_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) (9, 1) =
    literalQ (3, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(3, 1)` and every paired column `j`. -/
theorem supply_row_7 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) j =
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
  · exact supply_7_8
  · exact supply_7_9
  · exact supply_7_10
  · exact supply_7_11
  · exact supply_7_12
  · exact supply_7_13
  · exact supply_7_14
  · exact supply_7_15
  · exact supply_7_16
  · exact supply_7_17
  · exact supply_7_18
  · exact supply_7_19

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(0, 0)`. -/
theorem supply_8_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (0, 0) =
    literalQ (4, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_8, lookup_literalQ_8_0] using supply_0_8

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(0, 1)`. -/
theorem supply_8_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (0, 1) =
    literalQ (4, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_8, lookup_literalQ_8_1] using supply_1_8

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(1, 0)`. -/
theorem supply_8_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (1, 0) =
    literalQ (4, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_8, lookup_literalQ_8_2] using supply_2_8

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(1, 1)`. -/
theorem supply_8_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (1, 1) =
    literalQ (4, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_8, lookup_literalQ_8_3] using supply_3_8

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(2, 0)`. -/
theorem supply_8_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (2, 0) =
    literalQ (4, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_8, lookup_literalQ_8_4] using supply_4_8

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(2, 1)`. -/
theorem supply_8_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (2, 1) =
    literalQ (4, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_8, lookup_literalQ_8_5] using supply_5_8

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(3, 0)`. -/
theorem supply_8_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (3, 0) =
    literalQ (4, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_8, lookup_literalQ_8_6] using supply_6_8

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(3, 1)`. -/
theorem supply_8_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (3, 1) =
    literalQ (4, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_8, lookup_literalQ_8_7] using supply_7_8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(4, 0)`. -/
theorem supply_8_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (4, 0) =
    literalQ (4, 0) (4, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(4, 1)`. -/
theorem supply_8_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (4, 1) =
    literalQ (4, 0) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(5, 0)`. -/
theorem supply_8_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (5, 0) =
    literalQ (4, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(5, 1)`. -/
theorem supply_8_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (5, 1) =
    literalQ (4, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(6, 0)`. -/
theorem supply_8_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (6, 0) =
    literalQ (4, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(6, 1)`. -/
theorem supply_8_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (6, 1) =
    literalQ (4, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(7, 0)`. -/
theorem supply_8_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (7, 0) =
    literalQ (4, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(7, 1)`. -/
theorem supply_8_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (7, 1) =
    literalQ (4, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(8, 0)`. -/
theorem supply_8_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (8, 0) =
    literalQ (4, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(8, 1)`. -/
theorem supply_8_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (8, 1) =
    literalQ (4, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(9, 0)`. -/
theorem supply_8_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (9, 0) =
    literalQ (4, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and column `(9, 1)`. -/
theorem supply_8_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) (9, 1) =
    literalQ (4, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 0)` and every paired column `j`. -/
theorem supply_row_8 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) j =
    literalQ (4, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_8_0
  · exact supply_8_1
  · exact supply_8_2
  · exact supply_8_3
  · exact supply_8_4
  · exact supply_8_5
  · exact supply_8_6
  · exact supply_8_7
  · exact supply_8_8
  · exact supply_8_9
  · exact supply_8_10
  · exact supply_8_11
  · exact supply_8_12
  · exact supply_8_13
  · exact supply_8_14
  · exact supply_8_15
  · exact supply_8_16
  · exact supply_8_17
  · exact supply_8_18
  · exact supply_8_19

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(0, 0)`. -/
theorem supply_9_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (0, 0) =
    literalQ (4, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_9, lookup_literalQ_9_0] using supply_0_9

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(0, 1)`. -/
theorem supply_9_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (0, 1) =
    literalQ (4, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_9, lookup_literalQ_9_1] using supply_1_9

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(1, 0)`. -/
theorem supply_9_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (1, 0) =
    literalQ (4, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_9, lookup_literalQ_9_2] using supply_2_9

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(1, 1)`. -/
theorem supply_9_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (1, 1) =
    literalQ (4, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_9, lookup_literalQ_9_3] using supply_3_9

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(2, 0)`. -/
theorem supply_9_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (2, 0) =
    literalQ (4, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_9, lookup_literalQ_9_4] using supply_4_9

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(2, 1)`. -/
theorem supply_9_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (2, 1) =
    literalQ (4, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_9, lookup_literalQ_9_5] using supply_5_9

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(3, 0)`. -/
theorem supply_9_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (3, 0) =
    literalQ (4, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_9, lookup_literalQ_9_6] using supply_6_9

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(3, 1)`. -/
theorem supply_9_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (3, 1) =
    literalQ (4, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_9, lookup_literalQ_9_7] using supply_7_9

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(4, 0)`. -/
theorem supply_9_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (4, 0) =
    literalQ (4, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_9, lookup_literalQ_9_8] using supply_8_9

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(4, 1)`. -/
theorem supply_9_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (4, 1) =
    literalQ (4, 1) (4, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(5, 0)`. -/
theorem supply_9_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (5, 0) =
    literalQ (4, 1) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(5, 1)`. -/
theorem supply_9_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (5, 1) =
    literalQ (4, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(6, 0)`. -/
theorem supply_9_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (6, 0) =
    literalQ (4, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(6, 1)`. -/
theorem supply_9_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (6, 1) =
    literalQ (4, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(7, 0)`. -/
theorem supply_9_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (7, 0) =
    literalQ (4, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(7, 1)`. -/
theorem supply_9_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (7, 1) =
    literalQ (4, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(8, 0)`. -/
theorem supply_9_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (8, 0) =
    literalQ (4, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(8, 1)`. -/
theorem supply_9_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (8, 1) =
    literalQ (4, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(9, 0)`. -/
theorem supply_9_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (9, 0) =
    literalQ (4, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and column `(9, 1)`. -/
theorem supply_9_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) (9, 1) =
    literalQ (4, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(4, 1)` and every paired column `j`. -/
theorem supply_row_9 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) j =
    literalQ (4, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_9_0
  · exact supply_9_1
  · exact supply_9_2
  · exact supply_9_3
  · exact supply_9_4
  · exact supply_9_5
  · exact supply_9_6
  · exact supply_9_7
  · exact supply_9_8
  · exact supply_9_9
  · exact supply_9_10
  · exact supply_9_11
  · exact supply_9_12
  · exact supply_9_13
  · exact supply_9_14
  · exact supply_9_15
  · exact supply_9_16
  · exact supply_9_17
  · exact supply_9_18
  · exact supply_9_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(0, 0)`. -/
theorem supply_10_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (0, 0) =
    literalQ (5, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_10, lookup_literalQ_10_0] using supply_0_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(0, 1)`. -/
theorem supply_10_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (0, 1) =
    literalQ (5, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_10, lookup_literalQ_10_1] using supply_1_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(1, 0)`. -/
theorem supply_10_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (1, 0) =
    literalQ (5, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_10, lookup_literalQ_10_2] using supply_2_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(1, 1)`. -/
theorem supply_10_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (1, 1) =
    literalQ (5, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_10, lookup_literalQ_10_3] using supply_3_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(2, 0)`. -/
theorem supply_10_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (2, 0) =
    literalQ (5, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_10, lookup_literalQ_10_4] using supply_4_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(2, 1)`. -/
theorem supply_10_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (2, 1) =
    literalQ (5, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_10, lookup_literalQ_10_5] using supply_5_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(3, 0)`. -/
theorem supply_10_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (3, 0) =
    literalQ (5, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_10, lookup_literalQ_10_6] using supply_6_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(3, 1)`. -/
theorem supply_10_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (3, 1) =
    literalQ (5, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_10, lookup_literalQ_10_7] using supply_7_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(4, 0)`. -/
theorem supply_10_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (4, 0) =
    literalQ (5, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_10, lookup_literalQ_10_8] using supply_8_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(4, 1)`. -/
theorem supply_10_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (4, 1) =
    literalQ (5, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_10, lookup_literalQ_10_9] using supply_9_10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(5, 0)`. -/
theorem supply_10_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (5, 0) =
    literalQ (5, 0) (5, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(5, 1)`. -/
theorem supply_10_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (5, 1) =
    literalQ (5, 0) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(6, 0)`. -/
theorem supply_10_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (6, 0) =
    literalQ (5, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(6, 1)`. -/
theorem supply_10_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (6, 1) =
    literalQ (5, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(7, 0)`. -/
theorem supply_10_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (7, 0) =
    literalQ (5, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(7, 1)`. -/
theorem supply_10_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (7, 1) =
    literalQ (5, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(8, 0)`. -/
theorem supply_10_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (8, 0) =
    literalQ (5, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(8, 1)`. -/
theorem supply_10_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (8, 1) =
    literalQ (5, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(9, 0)`. -/
theorem supply_10_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (9, 0) =
    literalQ (5, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and column `(9, 1)`. -/
theorem supply_10_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) (9, 1) =
    literalQ (5, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 0)` and every paired column `j`. -/
theorem supply_row_10 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) j =
    literalQ (5, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_10_0
  · exact supply_10_1
  · exact supply_10_2
  · exact supply_10_3
  · exact supply_10_4
  · exact supply_10_5
  · exact supply_10_6
  · exact supply_10_7
  · exact supply_10_8
  · exact supply_10_9
  · exact supply_10_10
  · exact supply_10_11
  · exact supply_10_12
  · exact supply_10_13
  · exact supply_10_14
  · exact supply_10_15
  · exact supply_10_16
  · exact supply_10_17
  · exact supply_10_18
  · exact supply_10_19

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(0, 0)`. -/
theorem supply_11_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (0, 0) =
    literalQ (5, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_11, lookup_literalQ_11_0] using supply_0_11

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(0, 1)`. -/
theorem supply_11_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (0, 1) =
    literalQ (5, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_11, lookup_literalQ_11_1] using supply_1_11

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(1, 0)`. -/
theorem supply_11_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (1, 0) =
    literalQ (5, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_11, lookup_literalQ_11_2] using supply_2_11

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(1, 1)`. -/
theorem supply_11_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (1, 1) =
    literalQ (5, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_11, lookup_literalQ_11_3] using supply_3_11

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(2, 0)`. -/
theorem supply_11_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (2, 0) =
    literalQ (5, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_11, lookup_literalQ_11_4] using supply_4_11

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(2, 1)`. -/
theorem supply_11_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (2, 1) =
    literalQ (5, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_11, lookup_literalQ_11_5] using supply_5_11

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(3, 0)`. -/
theorem supply_11_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (3, 0) =
    literalQ (5, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_11, lookup_literalQ_11_6] using supply_6_11

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(3, 1)`. -/
theorem supply_11_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (3, 1) =
    literalQ (5, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_11, lookup_literalQ_11_7] using supply_7_11

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(4, 0)`. -/
theorem supply_11_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (4, 0) =
    literalQ (5, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_11, lookup_literalQ_11_8] using supply_8_11

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(4, 1)`. -/
theorem supply_11_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (4, 1) =
    literalQ (5, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_11, lookup_literalQ_11_9] using supply_9_11

/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(5, 0)`. -/
theorem supply_11_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (5, 0) =
    literalQ (5, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_11, lookup_literalQ_11_10] using supply_10_11

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(5, 1)`. -/
theorem supply_11_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (5, 1) =
    literalQ (5, 1) (5, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(6, 0)`. -/
theorem supply_11_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (6, 0) =
    literalQ (5, 1) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(6, 1)`. -/
theorem supply_11_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (6, 1) =
    literalQ (5, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(7, 0)`. -/
theorem supply_11_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (7, 0) =
    literalQ (5, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(7, 1)`. -/
theorem supply_11_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (7, 1) =
    literalQ (5, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(8, 0)`. -/
theorem supply_11_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (8, 0) =
    literalQ (5, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(8, 1)`. -/
theorem supply_11_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (8, 1) =
    literalQ (5, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(9, 0)`. -/
theorem supply_11_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (9, 0) =
    literalQ (5, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and column `(9, 1)`. -/
theorem supply_11_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) (9, 1) =
    literalQ (5, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the memory-eight certificate at the lower
endpoint `187/100` agrees with the literal table at row `(5, 1)` and every paired column `j`. -/
theorem supply_row_11 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) j =
    literalQ (5, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_11_0
  · exact supply_11_1
  · exact supply_11_2
  · exact supply_11_3
  · exact supply_11_4
  · exact supply_11_5
  · exact supply_11_6
  · exact supply_11_7
  · exact supply_11_8
  · exact supply_11_9
  · exact supply_11_10
  · exact supply_11_11
  · exact supply_11_12
  · exact supply_11_13
  · exact supply_11_14
  · exact supply_11_15
  · exact supply_11_16
  · exact supply_11_17
  · exact supply_11_18
  · exact supply_11_19

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(0, 0)`. -/
theorem supply_12_0 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (0, 0) =
    literalQ (6, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_12, lookup_literalQ_12_0] using supply_0_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(0, 1)`. -/
theorem supply_12_1 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (0, 1) =
    literalQ (6, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_12, lookup_literalQ_12_1] using supply_1_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(1, 0)`. -/
theorem supply_12_2 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (1, 0) =
    literalQ (6, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_12, lookup_literalQ_12_2] using supply_2_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(1, 1)`. -/
theorem supply_12_3 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (1, 1) =
    literalQ (6, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_12, lookup_literalQ_12_3] using supply_3_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(2, 0)`. -/
theorem supply_12_4 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (2, 0) =
    literalQ (6, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_12, lookup_literalQ_12_4] using supply_4_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(2, 1)`. -/
theorem supply_12_5 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (2, 1) =
    literalQ (6, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_12, lookup_literalQ_12_5] using supply_5_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(3, 0)`. -/
theorem supply_12_6 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (3, 0) =
    literalQ (6, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_12, lookup_literalQ_12_6] using supply_6_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(3, 1)`. -/
theorem supply_12_7 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (3, 1) =
    literalQ (6, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_12, lookup_literalQ_12_7] using supply_7_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(4, 0)`. -/
theorem supply_12_8 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (4, 0) =
    literalQ (6, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_12, lookup_literalQ_12_8] using supply_8_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(4, 1)`. -/
theorem supply_12_9 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (4, 1) =
    literalQ (6, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_12, lookup_literalQ_12_9] using supply_9_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(5, 0)`. -/
theorem supply_12_10 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (5, 0) =
    literalQ (6, 0) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_12, lookup_literalQ_12_10] using supply_10_12

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(5, 1)`. -/
theorem supply_12_11 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (5, 1) =
    literalQ (6, 0) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_12, lookup_literalQ_12_11] using supply_11_12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(6, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_12 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (6, 0) =
    literalQ (6, 0) (6, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(6, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_13 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (6, 1) =
    literalQ (6, 0) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(7, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_14 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (7, 0) =
    literalQ (6, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(7, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_15 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (7, 1) =
    literalQ (6, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(8, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_16 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (8, 0) =
    literalQ (6, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(8, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_17 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (8, 1) =
    literalQ (6, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(9, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_18 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (9, 0) =
    literalQ (6, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and column `(9, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_12_19 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) (9, 1) =
    literalQ (6, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 0)` and every paired column `j`. -/
theorem supply_row_12 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) j =
    literalQ (6, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_12_0
  · exact supply_12_1
  · exact supply_12_2
  · exact supply_12_3
  · exact supply_12_4
  · exact supply_12_5
  · exact supply_12_6
  · exact supply_12_7
  · exact supply_12_8
  · exact supply_12_9
  · exact supply_12_10
  · exact supply_12_11
  · exact supply_12_12
  · exact supply_12_13
  · exact supply_12_14
  · exact supply_12_15
  · exact supply_12_16
  · exact supply_12_17
  · exact supply_12_18
  · exact supply_12_19

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(0, 0)`. -/
theorem supply_13_0 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (0, 0) =
    literalQ (6, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_13, lookup_literalQ_13_0] using supply_0_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(0, 1)`. -/
theorem supply_13_1 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (0, 1) =
    literalQ (6, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_13, lookup_literalQ_13_1] using supply_1_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(1, 0)`. -/
theorem supply_13_2 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (1, 0) =
    literalQ (6, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_13, lookup_literalQ_13_2] using supply_2_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(1, 1)`. -/
theorem supply_13_3 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (1, 1) =
    literalQ (6, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_13, lookup_literalQ_13_3] using supply_3_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(2, 0)`. -/
theorem supply_13_4 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (2, 0) =
    literalQ (6, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_13, lookup_literalQ_13_4] using supply_4_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(2, 1)`. -/
theorem supply_13_5 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (2, 1) =
    literalQ (6, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_13, lookup_literalQ_13_5] using supply_5_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(3, 0)`. -/
theorem supply_13_6 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (3, 0) =
    literalQ (6, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_13, lookup_literalQ_13_6] using supply_6_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(3, 1)`. -/
theorem supply_13_7 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (3, 1) =
    literalQ (6, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_13, lookup_literalQ_13_7] using supply_7_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(4, 0)`. -/
theorem supply_13_8 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (4, 0) =
    literalQ (6, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_13, lookup_literalQ_13_8] using supply_8_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(4, 1)`. -/
theorem supply_13_9 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (4, 1) =
    literalQ (6, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_13, lookup_literalQ_13_9] using supply_9_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(5, 0)`. -/
theorem supply_13_10 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (5, 0) =
    literalQ (6, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_13, lookup_literalQ_13_10] using supply_10_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(5, 1)`. -/
theorem supply_13_11 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (5, 1) =
    literalQ (6, 1) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_13, lookup_literalQ_13_11] using supply_11_13

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(6, 0)`. -/
theorem supply_13_12 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (6, 0) =
    literalQ (6, 1) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_13, lookup_literalQ_13_12] using supply_12_13

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(6, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_13_13 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (6, 1) =
    literalQ (6, 1) (6, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(7, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_13_14 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (7, 0) =
    literalQ (6, 1) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(7, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_13_15 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (7, 1) =
    literalQ (6, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(8, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_13_16 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (8, 0) =
    literalQ (6, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(8, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_13_17 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (8, 1) =
    literalQ (6, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(9, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_13_18 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (9, 0) =
    literalQ (6, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and column `(9, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_13_19 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) (9, 1) =
    literalQ (6, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(6, 1)` and every paired column `j`. -/
theorem supply_row_13 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) j =
    literalQ (6, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_13_0
  · exact supply_13_1
  · exact supply_13_2
  · exact supply_13_3
  · exact supply_13_4
  · exact supply_13_5
  · exact supply_13_6
  · exact supply_13_7
  · exact supply_13_8
  · exact supply_13_9
  · exact supply_13_10
  · exact supply_13_11
  · exact supply_13_12
  · exact supply_13_13
  · exact supply_13_14
  · exact supply_13_15
  · exact supply_13_16
  · exact supply_13_17
  · exact supply_13_18
  · exact supply_13_19

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(0, 0)`. -/
theorem supply_14_0 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (0, 0) =
    literalQ (7, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_14, lookup_literalQ_14_0] using supply_0_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(0, 1)`. -/
theorem supply_14_1 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (0, 1) =
    literalQ (7, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_14, lookup_literalQ_14_1] using supply_1_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(1, 0)`. -/
theorem supply_14_2 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (1, 0) =
    literalQ (7, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_14, lookup_literalQ_14_2] using supply_2_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(1, 1)`. -/
theorem supply_14_3 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (1, 1) =
    literalQ (7, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_14, lookup_literalQ_14_3] using supply_3_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(2, 0)`. -/
theorem supply_14_4 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (2, 0) =
    literalQ (7, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_14, lookup_literalQ_14_4] using supply_4_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(2, 1)`. -/
theorem supply_14_5 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (2, 1) =
    literalQ (7, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_14, lookup_literalQ_14_5] using supply_5_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(3, 0)`. -/
theorem supply_14_6 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (3, 0) =
    literalQ (7, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_14, lookup_literalQ_14_6] using supply_6_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(3, 1)`. -/
theorem supply_14_7 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (3, 1) =
    literalQ (7, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_14, lookup_literalQ_14_7] using supply_7_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(4, 0)`. -/
theorem supply_14_8 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (4, 0) =
    literalQ (7, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_14, lookup_literalQ_14_8] using supply_8_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(4, 1)`. -/
theorem supply_14_9 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (4, 1) =
    literalQ (7, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_14, lookup_literalQ_14_9] using supply_9_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(5, 0)`. -/
theorem supply_14_10 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (5, 0) =
    literalQ (7, 0) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_14, lookup_literalQ_14_10] using supply_10_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(5, 1)`. -/
theorem supply_14_11 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (5, 1) =
    literalQ (7, 0) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_14, lookup_literalQ_14_11] using supply_11_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(6, 0)`. -/
theorem supply_14_12 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (6, 0) =
    literalQ (7, 0) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_14, lookup_literalQ_14_12] using supply_12_14

/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(6, 1)`. -/
theorem supply_14_13 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (6, 1) =
    literalQ (7, 0) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_14, lookup_literalQ_14_13] using supply_13_14

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(7, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_14_14 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (7, 0) =
    literalQ (7, 0) (7, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(7, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_14_15 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (7, 1) =
    literalQ (7, 0) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(8, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_14_16 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (8, 0) =
    literalQ (7, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(8, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_14_17 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (8, 1) =
    literalQ (7, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(9, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_14_18 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (9, 0) =
    literalQ (7, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` and column `(9, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_14_19 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) (9, 1) =
    literalQ (7, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed rational supply matrix for the CaseThree memory-eight certificate
at the lower endpoint `187/100` agrees with the literal table at row `(7, 0)` for every paired column `j`. -/
theorem supply_row_14 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) j =
    literalQ (7, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_14_0
  · exact supply_14_1
  · exact supply_14_2
  · exact supply_14_3
  · exact supply_14_4
  · exact supply_14_5
  · exact supply_14_6
  · exact supply_14_7
  · exact supply_14_8
  · exact supply_14_9
  · exact supply_14_10
  · exact supply_14_11
  · exact supply_14_12
  · exact supply_14_13
  · exact supply_14_14
  · exact supply_14_15
  · exact supply_14_16
  · exact supply_14_17
  · exact supply_14_18
  · exact supply_14_19

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(0, 0)`. -/
theorem supply_15_0 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (0, 0) =
    literalQ (7, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_15, lookup_literalQ_15_0] using supply_0_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(0, 1)`. -/
theorem supply_15_1 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (0, 1) =
    literalQ (7, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_15, lookup_literalQ_15_1] using supply_1_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(1, 0)`. -/
theorem supply_15_2 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (1, 0) =
    literalQ (7, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_15, lookup_literalQ_15_2] using supply_2_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(1, 1)`. -/
theorem supply_15_3 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (1, 1) =
    literalQ (7, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_15, lookup_literalQ_15_3] using supply_3_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(2, 0)`. -/
theorem supply_15_4 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (2, 0) =
    literalQ (7, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_15, lookup_literalQ_15_4] using supply_4_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(2, 1)`. -/
theorem supply_15_5 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (2, 1) =
    literalQ (7, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_15, lookup_literalQ_15_5] using supply_5_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(3, 0)`. -/
theorem supply_15_6 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (3, 0) =
    literalQ (7, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_15, lookup_literalQ_15_6] using supply_6_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(3, 1)`. -/
theorem supply_15_7 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (3, 1) =
    literalQ (7, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_15, lookup_literalQ_15_7] using supply_7_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(4, 0)`. -/
theorem supply_15_8 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (4, 0) =
    literalQ (7, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_15, lookup_literalQ_15_8] using supply_8_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(4, 1)`. -/
theorem supply_15_9 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (4, 1) =
    literalQ (7, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_15, lookup_literalQ_15_9] using supply_9_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(5, 0)`. -/
theorem supply_15_10 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (5, 0) =
    literalQ (7, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_15, lookup_literalQ_15_10] using supply_10_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(5, 1)`. -/
theorem supply_15_11 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (5, 1) =
    literalQ (7, 1) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_15, lookup_literalQ_15_11] using supply_11_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(6, 0)`. -/
theorem supply_15_12 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (6, 0) =
    literalQ (7, 1) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_15, lookup_literalQ_15_12] using supply_12_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(6, 1)`. -/
theorem supply_15_13 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (6, 1) =
    literalQ (7, 1) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_15, lookup_literalQ_15_13] using supply_13_15

/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(7, 0)`. -/
theorem supply_15_14 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (7, 0) =
    literalQ (7, 1) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_15, lookup_literalQ_15_14] using supply_14_15

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(7, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_15_15 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (7, 1) =
    literalQ (7, 1) (7, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(8, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_15_16 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (8, 0) =
    literalQ (7, 1) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(8, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_15_17 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (8, 1) =
    literalQ (7, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(9, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_15_18 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (9, 0) =
    literalQ (7, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` at column `(9, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_15_19 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) (9, 1) =
    literalQ (7, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the CaseThree memory-eight certificate, the
reconstructed rational supply matrix agrees with the literal table in row `(7, 1)` for every paired column `j`. -/
theorem supply_row_15 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) j =
    literalQ (7, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_15_0
  · exact supply_15_1
  · exact supply_15_2
  · exact supply_15_3
  · exact supply_15_4
  · exact supply_15_5
  · exact supply_15_6
  · exact supply_15_7
  · exact supply_15_8
  · exact supply_15_9
  · exact supply_15_10
  · exact supply_15_11
  · exact supply_15_12
  · exact supply_15_13
  · exact supply_15_14
  · exact supply_15_15
  · exact supply_15_16
  · exact supply_15_17
  · exact supply_15_18
  · exact supply_15_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(0, 0)`. -/
theorem supply_16_0 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (0, 0) =
    literalQ (8, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_16, lookup_literalQ_16_0] using supply_0_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(0, 1)`. -/
theorem supply_16_1 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (0, 1) =
    literalQ (8, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_16, lookup_literalQ_16_1] using supply_1_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(1, 0)`. -/
theorem supply_16_2 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (1, 0) =
    literalQ (8, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_16, lookup_literalQ_16_2] using supply_2_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(1, 1)`. -/
theorem supply_16_3 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (1, 1) =
    literalQ (8, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_16, lookup_literalQ_16_3] using supply_3_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(2, 0)`. -/
theorem supply_16_4 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (2, 0) =
    literalQ (8, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_16, lookup_literalQ_16_4] using supply_4_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(2, 1)`. -/
theorem supply_16_5 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (2, 1) =
    literalQ (8, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_16, lookup_literalQ_16_5] using supply_5_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(3, 0)`. -/
theorem supply_16_6 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (3, 0) =
    literalQ (8, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_16, lookup_literalQ_16_6] using supply_6_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(3, 1)`. -/
theorem supply_16_7 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (3, 1) =
    literalQ (8, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_16, lookup_literalQ_16_7] using supply_7_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(4, 0)`. -/
theorem supply_16_8 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (4, 0) =
    literalQ (8, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_16, lookup_literalQ_16_8] using supply_8_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(4, 1)`. -/
theorem supply_16_9 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (4, 1) =
    literalQ (8, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_16, lookup_literalQ_16_9] using supply_9_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(5, 0)`. -/
theorem supply_16_10 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (5, 0) =
    literalQ (8, 0) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_16, lookup_literalQ_16_10] using supply_10_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(5, 1)`. -/
theorem supply_16_11 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (5, 1) =
    literalQ (8, 0) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_16, lookup_literalQ_16_11] using supply_11_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(6, 0)`. -/
theorem supply_16_12 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (6, 0) =
    literalQ (8, 0) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_16, lookup_literalQ_16_12] using supply_12_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(6, 1)`. -/
theorem supply_16_13 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (6, 1) =
    literalQ (8, 0) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_16, lookup_literalQ_16_13] using supply_13_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(7, 0)`. -/
theorem supply_16_14 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (7, 0) =
    literalQ (8, 0) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_16, lookup_literalQ_16_14] using supply_14_16

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(7, 1)`. -/
theorem supply_16_15 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (7, 1) =
    literalQ (8, 0) (7, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_15_16, lookup_literalQ_16_15] using supply_15_16

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(8, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_16_16 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (8, 0) =
    literalQ (8, 0) (8, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(8, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_16_17 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (8, 1) =
    literalQ (8, 0) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(9, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_16_18 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (9, 0) =
    literalQ (8, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` at column `(9, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_16_19 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) (9, 1) =
    literalQ (8, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 0)` for every column
`j : Fin 10 × Fin 2`. -/
theorem supply_row_16 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) j =
    literalQ (8, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_16_0
  · exact supply_16_1
  · exact supply_16_2
  · exact supply_16_3
  · exact supply_16_4
  · exact supply_16_5
  · exact supply_16_6
  · exact supply_16_7
  · exact supply_16_8
  · exact supply_16_9
  · exact supply_16_10
  · exact supply_16_11
  · exact supply_16_12
  · exact supply_16_13
  · exact supply_16_14
  · exact supply_16_15
  · exact supply_16_16
  · exact supply_16_17
  · exact supply_16_18
  · exact supply_16_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(0, 0)`. -/
theorem supply_17_0 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (0, 0) =
    literalQ (8, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_17, lookup_literalQ_17_0] using supply_0_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(0, 1)`. -/
theorem supply_17_1 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (0, 1) =
    literalQ (8, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_17, lookup_literalQ_17_1] using supply_1_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(1, 0)`. -/
theorem supply_17_2 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (1, 0) =
    literalQ (8, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_17, lookup_literalQ_17_2] using supply_2_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(1, 1)`. -/
theorem supply_17_3 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (1, 1) =
    literalQ (8, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_17, lookup_literalQ_17_3] using supply_3_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(2, 0)`. -/
theorem supply_17_4 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (2, 0) =
    literalQ (8, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_17, lookup_literalQ_17_4] using supply_4_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(2, 1)`. -/
theorem supply_17_5 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (2, 1) =
    literalQ (8, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_17, lookup_literalQ_17_5] using supply_5_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(3, 0)`. -/
theorem supply_17_6 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (3, 0) =
    literalQ (8, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_17, lookup_literalQ_17_6] using supply_6_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(3, 1)`. -/
theorem supply_17_7 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (3, 1) =
    literalQ (8, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_17, lookup_literalQ_17_7] using supply_7_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(4, 0)`. -/
theorem supply_17_8 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (4, 0) =
    literalQ (8, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_17, lookup_literalQ_17_8] using supply_8_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(4, 1)`. -/
theorem supply_17_9 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (4, 1) =
    literalQ (8, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_17, lookup_literalQ_17_9] using supply_9_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(5, 0)`. -/
theorem supply_17_10 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (5, 0) =
    literalQ (8, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_17, lookup_literalQ_17_10] using supply_10_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(5, 1)`. -/
theorem supply_17_11 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (5, 1) =
    literalQ (8, 1) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_17, lookup_literalQ_17_11] using supply_11_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(6, 0)`. -/
theorem supply_17_12 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (6, 0) =
    literalQ (8, 1) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_17, lookup_literalQ_17_12] using supply_12_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(6, 1)`. -/
theorem supply_17_13 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (6, 1) =
    literalQ (8, 1) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_17, lookup_literalQ_17_13] using supply_13_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(7, 0)`. -/
theorem supply_17_14 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (7, 0) =
    literalQ (8, 1) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_17, lookup_literalQ_17_14] using supply_14_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(7, 1)`. -/
theorem supply_17_15 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (7, 1) =
    literalQ (8, 1) (7, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_15_17, lookup_literalQ_17_15] using supply_15_17

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(8, 0)`. -/
theorem supply_17_16 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (8, 0) =
    literalQ (8, 1) (8, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_16_17, lookup_literalQ_17_16] using supply_16_17

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(8, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_17_17 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (8, 1) =
    literalQ (8, 1) (8, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(9, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_17_18 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (9, 0) =
    literalQ (8, 1) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` at column `(9, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_17_19 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) (9, 1) =
    literalQ (8, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(8, 1)` for every column
`j : Fin 10 × Fin 2`. -/
theorem supply_row_17 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) j =
    literalQ (8, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_17_0
  · exact supply_17_1
  · exact supply_17_2
  · exact supply_17_3
  · exact supply_17_4
  · exact supply_17_5
  · exact supply_17_6
  · exact supply_17_7
  · exact supply_17_8
  · exact supply_17_9
  · exact supply_17_10
  · exact supply_17_11
  · exact supply_17_12
  · exact supply_17_13
  · exact supply_17_14
  · exact supply_17_15
  · exact supply_17_16
  · exact supply_17_17
  · exact supply_17_18
  · exact supply_17_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(0, 0)`. -/
theorem supply_18_0 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (0, 0) =
    literalQ (9, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_18, lookup_literalQ_18_0] using supply_0_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(0, 1)`. -/
theorem supply_18_1 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (0, 1) =
    literalQ (9, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_18, lookup_literalQ_18_1] using supply_1_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(1, 0)`. -/
theorem supply_18_2 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (1, 0) =
    literalQ (9, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_18, lookup_literalQ_18_2] using supply_2_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(1, 1)`. -/
theorem supply_18_3 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (1, 1) =
    literalQ (9, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_18, lookup_literalQ_18_3] using supply_3_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(2, 0)`. -/
theorem supply_18_4 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (2, 0) =
    literalQ (9, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_18, lookup_literalQ_18_4] using supply_4_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(2, 1)`. -/
theorem supply_18_5 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (2, 1) =
    literalQ (9, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_18, lookup_literalQ_18_5] using supply_5_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(3, 0)`. -/
theorem supply_18_6 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (3, 0) =
    literalQ (9, 0) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_18, lookup_literalQ_18_6] using supply_6_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(3, 1)`. -/
theorem supply_18_7 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (3, 1) =
    literalQ (9, 0) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_18, lookup_literalQ_18_7] using supply_7_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(4, 0)`. -/
theorem supply_18_8 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (4, 0) =
    literalQ (9, 0) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_18, lookup_literalQ_18_8] using supply_8_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(4, 1)`. -/
theorem supply_18_9 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (4, 1) =
    literalQ (9, 0) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_18, lookup_literalQ_18_9] using supply_9_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(5, 0)`. -/
theorem supply_18_10 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (5, 0) =
    literalQ (9, 0) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_18, lookup_literalQ_18_10] using supply_10_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(5, 1)`. -/
theorem supply_18_11 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (5, 1) =
    literalQ (9, 0) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_18, lookup_literalQ_18_11] using supply_11_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(6, 0)`. -/
theorem supply_18_12 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (6, 0) =
    literalQ (9, 0) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_18, lookup_literalQ_18_12] using supply_12_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(6, 1)`. -/
theorem supply_18_13 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (6, 1) =
    literalQ (9, 0) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_18, lookup_literalQ_18_13] using supply_13_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(7, 0)`. -/
theorem supply_18_14 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (7, 0) =
    literalQ (9, 0) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_18, lookup_literalQ_18_14] using supply_14_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(7, 1)`. -/
theorem supply_18_15 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (7, 1) =
    literalQ (9, 0) (7, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_15_18, lookup_literalQ_18_15] using supply_15_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(8, 0)`. -/
theorem supply_18_16 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (8, 0) =
    literalQ (9, 0) (8, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_16_18, lookup_literalQ_18_16] using supply_16_18

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(8, 1)`. -/
theorem supply_18_17 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (8, 1) =
    literalQ (9, 0) (8, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_17_18, lookup_literalQ_18_17] using supply_17_18

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(9, 0)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_18_18 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (9, 0) =
    literalQ (9, 0) (9, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` at column `(9, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_18_19 : supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) (9, 1) =
    literalQ (9, 0) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 0)` for every column
`j : Fin 10 × Fin 2`. -/
theorem supply_row_18 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) j =
    literalQ (9, 0) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_18_0
  · exact supply_18_1
  · exact supply_18_2
  · exact supply_18_3
  · exact supply_18_4
  · exact supply_18_5
  · exact supply_18_6
  · exact supply_18_7
  · exact supply_18_8
  · exact supply_18_9
  · exact supply_18_10
  · exact supply_18_11
  · exact supply_18_12
  · exact supply_18_13
  · exact supply_18_14
  · exact supply_18_15
  · exact supply_18_16
  · exact supply_18_17
  · exact supply_18_18
  · exact supply_18_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(0, 0)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_0 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (0, 0) =
    literalQ (9, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_19, lookup_literalQ_19_0] using supply_0_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(0, 1)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_1 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (0, 1) =
    literalQ (9, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_19, lookup_literalQ_19_1] using supply_1_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(1, 0)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_2 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (1, 0) =
    literalQ (9, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_19, lookup_literalQ_19_2] using supply_2_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(1, 1)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_3 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (1, 1) =
    literalQ (9, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_19, lookup_literalQ_19_3] using supply_3_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(2, 0)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_4 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (2, 0) =
    literalQ (9, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_19, lookup_literalQ_19_4] using supply_4_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(2, 1)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_5 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (2, 1) =
    literalQ (9, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_19, lookup_literalQ_19_5] using supply_5_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(3, 0)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_6 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (3, 0) =
    literalQ (9, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_19, lookup_literalQ_19_6] using supply_6_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(3, 1)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_7 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (3, 1) =
    literalQ (9, 1) (3, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_7_19, lookup_literalQ_19_7] using supply_7_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(4, 0)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_8 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (4, 0) =
    literalQ (9, 1) (4, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_8_19, lookup_literalQ_19_8] using supply_8_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(4, 1)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_9 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (4, 1) =
    literalQ (9, 1) (4, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_9_19, lookup_literalQ_19_9] using supply_9_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(5, 0)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_10 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (5, 0) =
    literalQ (9, 1) (5, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_10_19, lookup_literalQ_19_10] using supply_10_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(5, 1)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_11 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (5, 1) =
    literalQ (9, 1) (5, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_11_19, lookup_literalQ_19_11] using supply_11_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(6, 0)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_12 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (6, 0) =
    literalQ (9, 1) (6, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_12_19, lookup_literalQ_19_12] using supply_12_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(6, 1)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_13 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (6, 1) =
    literalQ (9, 1) (6, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_13_19, lookup_literalQ_19_13] using supply_13_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(7, 0)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_14 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (7, 0) =
    literalQ (9, 1) (7, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_14_19, lookup_literalQ_19_14] using supply_14_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(7, 1)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_15 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (7, 1) =
    literalQ (9, 1) (7, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_15_19, lookup_literalQ_19_15] using supply_15_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(8, 0)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_16 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (8, 0) =
    literalQ (9, 1) (8, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_16_19, lookup_literalQ_19_16] using supply_16_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(8, 1)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_17 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (8, 1) =
    literalQ (9, 1) (8, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_17_19, lookup_literalQ_19_17] using supply_17_19

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(9, 0)`.
Symmetry identifies the value with the transposed entry. -/
theorem supply_19_18 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (9, 0) =
    literalQ (9, 1) (9, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_18_19, lookup_literalQ_19_18] using supply_18_19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` at column `(9, 1)`.
Symbolic sparse expansion reduces the entry to exact rational arithmetic. -/
theorem supply_19_19 :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) (9, 1) =
    literalQ (9, 1) (9, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- At the lower endpoint `187/100` of the memory-eight certificate, the reconstructed
rational supply matrix agrees with the literal table in row `(9, 1)` for every column
`j : Fin 10 × Fin 2`. -/
theorem supply_row_19 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) j =
    literalQ (9, 1) j := by
  rcases j with ⟨j, b⟩
  fin_cases j <;> fin_cases b
  · exact supply_19_0
  · exact supply_19_1
  · exact supply_19_2
  · exact supply_19_3
  · exact supply_19_4
  · exact supply_19_5
  · exact supply_19_6
  · exact supply_19_7
  · exact supply_19_8
  · exact supply_19_9
  · exact supply_19_10
  · exact supply_19_11
  · exact supply_19_12
  · exact supply_19_13
  · exact supply_19_14
  · exact supply_19_15
  · exact supply_19_16
  · exact supply_19_17
  · exact supply_19_18
  · exact supply_19_19

/-- The rational supply matrix reconstructed from the quadratic definition at the
memory-eight lower endpoint `187/100` agrees entrywise with the exact literal table. -/
theorem supplyMatrix_eq : supplyMatrix caseThree (endpointGamma caseThree .lower) = literalQ := by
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
  · exact supply_row_8 j
  · exact supply_row_9 j
  · exact supply_row_10 j
  · exact supply_row_11 j
  · exact supply_row_12 j
  · exact supply_row_13 j
  · exact supply_row_14 j
  · exact supply_row_15 j
  · exact supply_row_16 j
  · exact supply_row_17 j
  · exact supply_row_18 j
  · exact supply_row_19 j

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 0)` and column `(0, 0)`. -/
theorem supply_0_0 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 0) (0, 0) =
    literalQ (0, 0) (0, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 0)` and column `(0, 1)`. -/
theorem supply_0_1 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 0) (0, 1) =
    literalQ (0, 0) (0, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 0)` and column `(1, 0)`. -/
theorem supply_0_2 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 0) (1, 0) =
    literalQ (0, 0) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 0)` and column `(1, 1)`. -/
theorem supply_0_3 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 0) (1, 1) =
    literalQ (0, 0) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 0)` and column `(2, 0)`. -/
theorem supply_0_4 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 0) (2, 0) =
    literalQ (0, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 0)` and column `(2, 1)`. -/
theorem supply_0_5 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 0) (2, 1) =
    literalQ (0, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 0)` and column `(3, 0)`. -/
theorem supply_0_6 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 0) (3, 0) =
    literalQ (0, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 0)` and column `(3, 1)`. -/
theorem supply_0_7 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 0) (3, 1) =
    literalQ (0, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 0)` and every column. -/
theorem supply_row_0 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 0) j =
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

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 1)` and column `(0, 0)`. -/
theorem supply_1_0 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 1) (0, 0) =
    literalQ (0, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_1, lookup_literalQ_1_0] using supply_0_1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 1)` and column `(0, 1)`. -/
theorem supply_1_1 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 1) (0, 1) =
    literalQ (0, 1) (0, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 1)` and column `(1, 0)`. -/
theorem supply_1_2 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 1) (1, 0) =
    literalQ (0, 1) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 1)` and column `(1, 1)`. -/
theorem supply_1_3 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 1) (1, 1) =
    literalQ (0, 1) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 1)` and column `(2, 0)`. -/
theorem supply_1_4 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 1) (2, 0) =
    literalQ (0, 1) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 1)` and column `(2, 1)`. -/
theorem supply_1_5 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 1) (2, 1) =
    literalQ (0, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 1)` and column `(3, 0)`. -/
theorem supply_1_6 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 1) (3, 0) =
    literalQ (0, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 1)` and column `(3, 1)`. -/
theorem supply_1_7 : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 1) (3, 1) =
    literalQ (0, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(0, 1)` and every column. -/
theorem supply_row_1 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 1) j =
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

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 0)` and column `(0, 0)`. -/
theorem supply_2_0 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 0) (0, 0) =
    literalQ (1, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_2, lookup_literalQ_2_0] using supply_0_2

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 0)` and column `(0, 1)`. -/
theorem supply_2_1 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 0) (0, 1) =
    literalQ (1, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_2, lookup_literalQ_2_1] using supply_1_2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 0)` and column `(1, 0)`. -/
theorem supply_2_2 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 0) (1, 0) =
    literalQ (1, 0) (1, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 0)` and column `(1, 1)`. -/
theorem supply_2_3 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 0) (1, 1) =
    literalQ (1, 0) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 0)` and column `(2, 0)`. -/
theorem supply_2_4 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 0) (2, 0) =
    literalQ (1, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 0)` and column `(2, 1)`. -/
theorem supply_2_5 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 0) (2, 1) =
    literalQ (1, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 0)` and column `(3, 0)`. -/
theorem supply_2_6 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 0) (3, 0) =
    literalQ (1, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 0)` and column `(3, 1)`. -/
theorem supply_2_7 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 0) (3, 1) =
    literalQ (1, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 0)` and every column. -/
theorem supply_row_2 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 0) j =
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

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 1)` and column `(0, 0)`. -/
theorem supply_3_0 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 1) (0, 0) =
    literalQ (1, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_3, lookup_literalQ_3_0] using supply_0_3

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 1)` and column `(0, 1)`. -/
theorem supply_3_1 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 1) (0, 1) =
    literalQ (1, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_3, lookup_literalQ_3_1] using supply_1_3

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 1)` and column `(1, 0)`. -/
theorem supply_3_2 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 1) (1, 0) =
    literalQ (1, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_3, lookup_literalQ_3_2] using supply_2_3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 1)` and column `(1, 1)`. -/
theorem supply_3_3 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 1) (1, 1) =
    literalQ (1, 1) (1, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 1)` and column `(2, 0)`. -/
theorem supply_3_4 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 1) (2, 0) =
    literalQ (1, 1) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 1)` and column `(2, 1)`. -/
theorem supply_3_5 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 1) (2, 1) =
    literalQ (1, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 1)` and column `(3, 0)`. -/
theorem supply_3_6 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 1) (3, 0) =
    literalQ (1, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 1)` and column `(3, 1)`. -/
theorem supply_3_7 : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 1) (3, 1) =
    literalQ (1, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(1, 1)` and every column. -/
theorem supply_row_3 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 1) j =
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

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 0)` and column `(0, 0)`. -/
theorem supply_4_0 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 0) (0, 0) =
    literalQ (2, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_4, lookup_literalQ_4_0] using supply_0_4

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 0)` and column `(0, 1)`. -/
theorem supply_4_1 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 0) (0, 1) =
    literalQ (2, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_4, lookup_literalQ_4_1] using supply_1_4

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 0)` and column `(1, 0)`. -/
theorem supply_4_2 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 0) (1, 0) =
    literalQ (2, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_4, lookup_literalQ_4_2] using supply_2_4

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 0)` and column `(1, 1)`. -/
theorem supply_4_3 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 0) (1, 1) =
    literalQ (2, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_4, lookup_literalQ_4_3] using supply_3_4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 0)` and column `(2, 0)`. -/
theorem supply_4_4 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 0) (2, 0) =
    literalQ (2, 0) (2, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 0)` and column `(2, 1)`. -/
theorem supply_4_5 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 0) (2, 1) =
    literalQ (2, 0) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 0)` and column `(3, 0)`. -/
theorem supply_4_6 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 0) (3, 0) =
    literalQ (2, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 0)` and column `(3, 1)`. -/
theorem supply_4_7 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 0) (3, 1) =
    literalQ (2, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 0)` and every column. -/
theorem supply_row_4 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 0) j =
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

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 1)` and column `(0, 0)`. -/
theorem supply_5_0 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 1) (0, 0) =
    literalQ (2, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_5, lookup_literalQ_5_0] using supply_0_5

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 1)` and column `(0, 1)`. -/
theorem supply_5_1 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 1) (0, 1) =
    literalQ (2, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_5, lookup_literalQ_5_1] using supply_1_5

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 1)` and column `(1, 0)`. -/
theorem supply_5_2 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 1) (1, 0) =
    literalQ (2, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_5, lookup_literalQ_5_2] using supply_2_5

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 1)` and column `(1, 1)`. -/
theorem supply_5_3 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 1) (1, 1) =
    literalQ (2, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_5, lookup_literalQ_5_3] using supply_3_5

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 1)` and column `(2, 0)`. -/
theorem supply_5_4 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 1) (2, 0) =
    literalQ (2, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_5, lookup_literalQ_5_4] using supply_4_5

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 1)` and column `(2, 1)`. -/
theorem supply_5_5 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 1) (2, 1) =
    literalQ (2, 1) (2, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 1)` and column `(3, 0)`. -/
theorem supply_5_6 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 1) (3, 0) =
    literalQ (2, 1) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 1)` and column `(3, 1)`. -/
theorem supply_5_7 : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 1) (3, 1) =
    literalQ (2, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(2, 1)` and every column. -/
theorem supply_row_5 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 1) j =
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

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 0)` and column `(0, 0)`. -/
theorem supply_6_0 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 0) (0, 0) =
    literalQ (3, 0) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_6, lookup_literalQ_6_0] using supply_0_6

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 0)` and column `(0, 1)`. -/
theorem supply_6_1 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 0) (0, 1) =
    literalQ (3, 0) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_6, lookup_literalQ_6_1] using supply_1_6

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 0)` and column `(1, 0)`. -/
theorem supply_6_2 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 0) (1, 0) =
    literalQ (3, 0) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_6, lookup_literalQ_6_2] using supply_2_6

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 0)` and column `(1, 1)`. -/
theorem supply_6_3 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 0) (1, 1) =
    literalQ (3, 0) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_6, lookup_literalQ_6_3] using supply_3_6

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 0)` and column `(2, 0)`. -/
theorem supply_6_4 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 0) (2, 0) =
    literalQ (3, 0) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_6, lookup_literalQ_6_4] using supply_4_6

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 0)` and column `(2, 1)`. -/
theorem supply_6_5 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 0) (2, 1) =
    literalQ (3, 0) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_6, lookup_literalQ_6_5] using supply_5_6

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 0)` and column `(3, 0)`. -/
theorem supply_6_6 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 0) (3, 0) =
    literalQ (3, 0) (3, 0) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 0)` and column `(3, 1)`. -/
theorem supply_6_7 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 0) (3, 1) =
    literalQ (3, 0) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 0)` and every column. -/
theorem supply_row_6 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 0) j =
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

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 1)` and column `(0, 0)`. -/
theorem supply_7_0 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 1) (0, 0) =
    literalQ (3, 1) (0, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_0_7, lookup_literalQ_7_0] using supply_0_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 1)` and column `(0, 1)`. -/
theorem supply_7_1 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 1) (0, 1) =
    literalQ (3, 1) (0, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_1_7, lookup_literalQ_7_1] using supply_1_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 1)` and column `(1, 0)`. -/
theorem supply_7_2 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 1) (1, 0) =
    literalQ (3, 1) (1, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_2_7, lookup_literalQ_7_2] using supply_2_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 1)` and column `(1, 1)`. -/
theorem supply_7_3 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 1) (1, 1) =
    literalQ (3, 1) (1, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_3_7, lookup_literalQ_7_3] using supply_3_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 1)` and column `(2, 0)`. -/
theorem supply_7_4 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 1) (2, 0) =
    literalQ (3, 1) (2, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_4_7, lookup_literalQ_7_4] using supply_4_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 1)` and column `(2, 1)`. -/
theorem supply_7_5 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 1) (2, 1) =
    literalQ (3, 1) (2, 1) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_5_7, lookup_literalQ_7_5] using supply_5_7

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 1)` and column `(3, 0)`. -/
theorem supply_7_6 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 1) (3, 0) =
    literalQ (3, 1) (3, 0) := by
  rw [supplyMatrix_comm]
  simpa only [lookup_literalQ_6_7, lookup_literalQ_7_6] using supply_6_7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 1)` and column `(3, 1)`. -/
theorem supply_7_7 : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 1) (3, 1) =
    literalQ (3, 1) (3, 1) := by
  rw [supplyMatrix_factored]
  simp only [supplyEntry, sum_block, Fin.sum_univ_succ]
  simp [productEntry, ADMM.FiniteMemory.Reconstruction.graphNormal,
    ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual]
  all_goals norm_num

/-- The reconstructed supply matrix at the lower endpoint of the memory-two
certificate agrees with the literal table at row `(3, 1)` and every column. -/
theorem supply_row_7 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 1) j =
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

/-- At the lower endpoint `3/2` of the memory-two certificate, the supply matrix
reconstructed from the quadratic definition agrees entrywise with the exact rational table. -/
theorem supplyMatrix_eq : supplyMatrix caseOne (endpointGamma caseOne .lower) = literalQ := by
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

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge
