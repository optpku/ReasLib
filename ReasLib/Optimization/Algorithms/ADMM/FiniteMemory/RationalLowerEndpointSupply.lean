module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseFourLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact rational verification of the memory-eight ADMM supply matrix at the lower
endpoint `47/25` by symbolic sparse expansion. -/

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

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge
