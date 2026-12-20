/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.DecideEntries

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseFourLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryTwoLowerEntries

/-! Exact rational verification of supply matrix entries for finite-memory ADMM
certificates at their lower endpoints.

The indexed row and entry lemmas specialize the matrix equalities in
paired-coordinate order. -/

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the memory-eight lower endpoint `47/25`, every entry of the exact rational
supply table agrees with the supply matrix reconstructed from the quadratic definition. -/
theorem supplyMatrix_eq : supplyMatrix caseFour (endpointGamma caseFour .lower) = literalQ := by
  apply Matrix.ext
  simp_rw [supplyMatrix_factored]
  admm_decide_entries

theorem supply_row_0 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 0) j =
    literalQ (0, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (0, 0)) j
theorem supply_0_0 : type_of% (supply_row_0 (0, 0)) := supply_row_0 (0, 0)
theorem supply_0_1 : type_of% (supply_row_0 (0, 1)) := supply_row_0 (0, 1)
theorem supply_0_2 : type_of% (supply_row_0 (1, 0)) := supply_row_0 (1, 0)
theorem supply_0_3 : type_of% (supply_row_0 (1, 1)) := supply_row_0 (1, 1)
theorem supply_0_4 : type_of% (supply_row_0 (2, 0)) := supply_row_0 (2, 0)
theorem supply_0_5 : type_of% (supply_row_0 (2, 1)) := supply_row_0 (2, 1)
theorem supply_0_6 : type_of% (supply_row_0 (3, 0)) := supply_row_0 (3, 0)
theorem supply_0_7 : type_of% (supply_row_0 (3, 1)) := supply_row_0 (3, 1)
theorem supply_0_8 : type_of% (supply_row_0 (4, 0)) := supply_row_0 (4, 0)
theorem supply_0_9 : type_of% (supply_row_0 (4, 1)) := supply_row_0 (4, 1)
theorem supply_0_10 : type_of% (supply_row_0 (5, 0)) := supply_row_0 (5, 0)
theorem supply_0_11 : type_of% (supply_row_0 (5, 1)) := supply_row_0 (5, 1)
theorem supply_0_12 : type_of% (supply_row_0 (6, 0)) := supply_row_0 (6, 0)
theorem supply_0_13 : type_of% (supply_row_0 (6, 1)) := supply_row_0 (6, 1)
theorem supply_0_14 : type_of% (supply_row_0 (7, 0)) := supply_row_0 (7, 0)
theorem supply_0_15 : type_of% (supply_row_0 (7, 1)) := supply_row_0 (7, 1)
theorem supply_0_16 : type_of% (supply_row_0 (8, 0)) := supply_row_0 (8, 0)
theorem supply_0_17 : type_of% (supply_row_0 (8, 1)) := supply_row_0 (8, 1)
theorem supply_0_18 : type_of% (supply_row_0 (9, 0)) := supply_row_0 (9, 0)
theorem supply_0_19 : type_of% (supply_row_0 (9, 1)) := supply_row_0 (9, 1)

theorem supply_row_1 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (0, 1) j =
    literalQ (0, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (0, 1)) j
theorem supply_1_0 : type_of% (supply_row_1 (0, 0)) := supply_row_1 (0, 0)
theorem supply_1_1 : type_of% (supply_row_1 (0, 1)) := supply_row_1 (0, 1)
theorem supply_1_2 : type_of% (supply_row_1 (1, 0)) := supply_row_1 (1, 0)
theorem supply_1_3 : type_of% (supply_row_1 (1, 1)) := supply_row_1 (1, 1)
theorem supply_1_4 : type_of% (supply_row_1 (2, 0)) := supply_row_1 (2, 0)
theorem supply_1_5 : type_of% (supply_row_1 (2, 1)) := supply_row_1 (2, 1)
theorem supply_1_6 : type_of% (supply_row_1 (3, 0)) := supply_row_1 (3, 0)
theorem supply_1_7 : type_of% (supply_row_1 (3, 1)) := supply_row_1 (3, 1)
theorem supply_1_8 : type_of% (supply_row_1 (4, 0)) := supply_row_1 (4, 0)
theorem supply_1_9 : type_of% (supply_row_1 (4, 1)) := supply_row_1 (4, 1)
theorem supply_1_10 : type_of% (supply_row_1 (5, 0)) := supply_row_1 (5, 0)
theorem supply_1_11 : type_of% (supply_row_1 (5, 1)) := supply_row_1 (5, 1)
theorem supply_1_12 : type_of% (supply_row_1 (6, 0)) := supply_row_1 (6, 0)
theorem supply_1_13 : type_of% (supply_row_1 (6, 1)) := supply_row_1 (6, 1)
theorem supply_1_14 : type_of% (supply_row_1 (7, 0)) := supply_row_1 (7, 0)
theorem supply_1_15 : type_of% (supply_row_1 (7, 1)) := supply_row_1 (7, 1)
theorem supply_1_16 : type_of% (supply_row_1 (8, 0)) := supply_row_1 (8, 0)
theorem supply_1_17 : type_of% (supply_row_1 (8, 1)) := supply_row_1 (8, 1)
theorem supply_1_18 : type_of% (supply_row_1 (9, 0)) := supply_row_1 (9, 0)
theorem supply_1_19 : type_of% (supply_row_1 (9, 1)) := supply_row_1 (9, 1)

theorem supply_row_2 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 0) j =
    literalQ (1, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (1, 0)) j
theorem supply_2_0 : type_of% (supply_row_2 (0, 0)) := supply_row_2 (0, 0)
theorem supply_2_1 : type_of% (supply_row_2 (0, 1)) := supply_row_2 (0, 1)
theorem supply_2_2 : type_of% (supply_row_2 (1, 0)) := supply_row_2 (1, 0)
theorem supply_2_3 : type_of% (supply_row_2 (1, 1)) := supply_row_2 (1, 1)
theorem supply_2_4 : type_of% (supply_row_2 (2, 0)) := supply_row_2 (2, 0)
theorem supply_2_5 : type_of% (supply_row_2 (2, 1)) := supply_row_2 (2, 1)
theorem supply_2_6 : type_of% (supply_row_2 (3, 0)) := supply_row_2 (3, 0)
theorem supply_2_7 : type_of% (supply_row_2 (3, 1)) := supply_row_2 (3, 1)
theorem supply_2_8 : type_of% (supply_row_2 (4, 0)) := supply_row_2 (4, 0)
theorem supply_2_9 : type_of% (supply_row_2 (4, 1)) := supply_row_2 (4, 1)
theorem supply_2_10 : type_of% (supply_row_2 (5, 0)) := supply_row_2 (5, 0)
theorem supply_2_11 : type_of% (supply_row_2 (5, 1)) := supply_row_2 (5, 1)
theorem supply_2_12 : type_of% (supply_row_2 (6, 0)) := supply_row_2 (6, 0)
theorem supply_2_13 : type_of% (supply_row_2 (6, 1)) := supply_row_2 (6, 1)
theorem supply_2_14 : type_of% (supply_row_2 (7, 0)) := supply_row_2 (7, 0)
theorem supply_2_15 : type_of% (supply_row_2 (7, 1)) := supply_row_2 (7, 1)
theorem supply_2_16 : type_of% (supply_row_2 (8, 0)) := supply_row_2 (8, 0)
theorem supply_2_17 : type_of% (supply_row_2 (8, 1)) := supply_row_2 (8, 1)
theorem supply_2_18 : type_of% (supply_row_2 (9, 0)) := supply_row_2 (9, 0)
theorem supply_2_19 : type_of% (supply_row_2 (9, 1)) := supply_row_2 (9, 1)

theorem supply_row_3 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (1, 1) j =
    literalQ (1, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (1, 1)) j
theorem supply_3_0 : type_of% (supply_row_3 (0, 0)) := supply_row_3 (0, 0)
theorem supply_3_1 : type_of% (supply_row_3 (0, 1)) := supply_row_3 (0, 1)
theorem supply_3_2 : type_of% (supply_row_3 (1, 0)) := supply_row_3 (1, 0)
theorem supply_3_3 : type_of% (supply_row_3 (1, 1)) := supply_row_3 (1, 1)
theorem supply_3_4 : type_of% (supply_row_3 (2, 0)) := supply_row_3 (2, 0)
theorem supply_3_5 : type_of% (supply_row_3 (2, 1)) := supply_row_3 (2, 1)
theorem supply_3_6 : type_of% (supply_row_3 (3, 0)) := supply_row_3 (3, 0)
theorem supply_3_7 : type_of% (supply_row_3 (3, 1)) := supply_row_3 (3, 1)
theorem supply_3_8 : type_of% (supply_row_3 (4, 0)) := supply_row_3 (4, 0)
theorem supply_3_9 : type_of% (supply_row_3 (4, 1)) := supply_row_3 (4, 1)
theorem supply_3_10 : type_of% (supply_row_3 (5, 0)) := supply_row_3 (5, 0)
theorem supply_3_11 : type_of% (supply_row_3 (5, 1)) := supply_row_3 (5, 1)
theorem supply_3_12 : type_of% (supply_row_3 (6, 0)) := supply_row_3 (6, 0)
theorem supply_3_13 : type_of% (supply_row_3 (6, 1)) := supply_row_3 (6, 1)
theorem supply_3_14 : type_of% (supply_row_3 (7, 0)) := supply_row_3 (7, 0)
theorem supply_3_15 : type_of% (supply_row_3 (7, 1)) := supply_row_3 (7, 1)
theorem supply_3_16 : type_of% (supply_row_3 (8, 0)) := supply_row_3 (8, 0)
theorem supply_3_17 : type_of% (supply_row_3 (8, 1)) := supply_row_3 (8, 1)
theorem supply_3_18 : type_of% (supply_row_3 (9, 0)) := supply_row_3 (9, 0)
theorem supply_3_19 : type_of% (supply_row_3 (9, 1)) := supply_row_3 (9, 1)

theorem supply_row_4 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 0) j =
    literalQ (2, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (2, 0)) j
theorem supply_4_0 : type_of% (supply_row_4 (0, 0)) := supply_row_4 (0, 0)
theorem supply_4_1 : type_of% (supply_row_4 (0, 1)) := supply_row_4 (0, 1)
theorem supply_4_2 : type_of% (supply_row_4 (1, 0)) := supply_row_4 (1, 0)
theorem supply_4_3 : type_of% (supply_row_4 (1, 1)) := supply_row_4 (1, 1)
theorem supply_4_4 : type_of% (supply_row_4 (2, 0)) := supply_row_4 (2, 0)
theorem supply_4_5 : type_of% (supply_row_4 (2, 1)) := supply_row_4 (2, 1)
theorem supply_4_6 : type_of% (supply_row_4 (3, 0)) := supply_row_4 (3, 0)
theorem supply_4_7 : type_of% (supply_row_4 (3, 1)) := supply_row_4 (3, 1)
theorem supply_4_8 : type_of% (supply_row_4 (4, 0)) := supply_row_4 (4, 0)
theorem supply_4_9 : type_of% (supply_row_4 (4, 1)) := supply_row_4 (4, 1)
theorem supply_4_10 : type_of% (supply_row_4 (5, 0)) := supply_row_4 (5, 0)
theorem supply_4_11 : type_of% (supply_row_4 (5, 1)) := supply_row_4 (5, 1)
theorem supply_4_12 : type_of% (supply_row_4 (6, 0)) := supply_row_4 (6, 0)
theorem supply_4_13 : type_of% (supply_row_4 (6, 1)) := supply_row_4 (6, 1)
theorem supply_4_14 : type_of% (supply_row_4 (7, 0)) := supply_row_4 (7, 0)
theorem supply_4_15 : type_of% (supply_row_4 (7, 1)) := supply_row_4 (7, 1)
theorem supply_4_16 : type_of% (supply_row_4 (8, 0)) := supply_row_4 (8, 0)
theorem supply_4_17 : type_of% (supply_row_4 (8, 1)) := supply_row_4 (8, 1)
theorem supply_4_18 : type_of% (supply_row_4 (9, 0)) := supply_row_4 (9, 0)
theorem supply_4_19 : type_of% (supply_row_4 (9, 1)) := supply_row_4 (9, 1)

theorem supply_row_5 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (2, 1) j =
    literalQ (2, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (2, 1)) j
theorem supply_5_0 : type_of% (supply_row_5 (0, 0)) := supply_row_5 (0, 0)
theorem supply_5_1 : type_of% (supply_row_5 (0, 1)) := supply_row_5 (0, 1)
theorem supply_5_2 : type_of% (supply_row_5 (1, 0)) := supply_row_5 (1, 0)
theorem supply_5_3 : type_of% (supply_row_5 (1, 1)) := supply_row_5 (1, 1)
theorem supply_5_4 : type_of% (supply_row_5 (2, 0)) := supply_row_5 (2, 0)
theorem supply_5_5 : type_of% (supply_row_5 (2, 1)) := supply_row_5 (2, 1)
theorem supply_5_6 : type_of% (supply_row_5 (3, 0)) := supply_row_5 (3, 0)
theorem supply_5_7 : type_of% (supply_row_5 (3, 1)) := supply_row_5 (3, 1)
theorem supply_5_8 : type_of% (supply_row_5 (4, 0)) := supply_row_5 (4, 0)
theorem supply_5_9 : type_of% (supply_row_5 (4, 1)) := supply_row_5 (4, 1)
theorem supply_5_10 : type_of% (supply_row_5 (5, 0)) := supply_row_5 (5, 0)
theorem supply_5_11 : type_of% (supply_row_5 (5, 1)) := supply_row_5 (5, 1)
theorem supply_5_12 : type_of% (supply_row_5 (6, 0)) := supply_row_5 (6, 0)
theorem supply_5_13 : type_of% (supply_row_5 (6, 1)) := supply_row_5 (6, 1)
theorem supply_5_14 : type_of% (supply_row_5 (7, 0)) := supply_row_5 (7, 0)
theorem supply_5_15 : type_of% (supply_row_5 (7, 1)) := supply_row_5 (7, 1)
theorem supply_5_16 : type_of% (supply_row_5 (8, 0)) := supply_row_5 (8, 0)
theorem supply_5_17 : type_of% (supply_row_5 (8, 1)) := supply_row_5 (8, 1)
theorem supply_5_18 : type_of% (supply_row_5 (9, 0)) := supply_row_5 (9, 0)
theorem supply_5_19 : type_of% (supply_row_5 (9, 1)) := supply_row_5 (9, 1)

theorem supply_row_6 (j : Fin 10 × Fin 2) : supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 0) j =
    literalQ (3, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (3, 0)) j
theorem supply_6_0 : type_of% (supply_row_6 (0, 0)) := supply_row_6 (0, 0)
theorem supply_6_1 : type_of% (supply_row_6 (0, 1)) := supply_row_6 (0, 1)
theorem supply_6_2 : type_of% (supply_row_6 (1, 0)) := supply_row_6 (1, 0)
theorem supply_6_3 : type_of% (supply_row_6 (1, 1)) := supply_row_6 (1, 1)
theorem supply_6_4 : type_of% (supply_row_6 (2, 0)) := supply_row_6 (2, 0)
theorem supply_6_5 : type_of% (supply_row_6 (2, 1)) := supply_row_6 (2, 1)
theorem supply_6_6 : type_of% (supply_row_6 (3, 0)) := supply_row_6 (3, 0)
theorem supply_6_7 : type_of% (supply_row_6 (3, 1)) := supply_row_6 (3, 1)
theorem supply_6_8 : type_of% (supply_row_6 (4, 0)) := supply_row_6 (4, 0)
theorem supply_6_9 : type_of% (supply_row_6 (4, 1)) := supply_row_6 (4, 1)
theorem supply_6_10 : type_of% (supply_row_6 (5, 0)) := supply_row_6 (5, 0)
theorem supply_6_11 : type_of% (supply_row_6 (5, 1)) := supply_row_6 (5, 1)
theorem supply_6_12 : type_of% (supply_row_6 (6, 0)) := supply_row_6 (6, 0)
theorem supply_6_13 : type_of% (supply_row_6 (6, 1)) := supply_row_6 (6, 1)
theorem supply_6_14 : type_of% (supply_row_6 (7, 0)) := supply_row_6 (7, 0)
theorem supply_6_15 : type_of% (supply_row_6 (7, 1)) := supply_row_6 (7, 1)
theorem supply_6_16 : type_of% (supply_row_6 (8, 0)) := supply_row_6 (8, 0)
theorem supply_6_17 : type_of% (supply_row_6 (8, 1)) := supply_row_6 (8, 1)
theorem supply_6_18 : type_of% (supply_row_6 (9, 0)) := supply_row_6 (9, 0)
theorem supply_6_19 : type_of% (supply_row_6 (9, 1)) := supply_row_6 (9, 1)

theorem supply_row_7 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (3, 1) j =
      literalQ (3, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (3, 1)) j
theorem supply_7_0 : type_of% (supply_row_7 (0, 0)) := supply_row_7 (0, 0)
theorem supply_7_1 : type_of% (supply_row_7 (0, 1)) := supply_row_7 (0, 1)
theorem supply_7_2 : type_of% (supply_row_7 (1, 0)) := supply_row_7 (1, 0)
theorem supply_7_3 : type_of% (supply_row_7 (1, 1)) := supply_row_7 (1, 1)
theorem supply_7_4 : type_of% (supply_row_7 (2, 0)) := supply_row_7 (2, 0)
theorem supply_7_5 : type_of% (supply_row_7 (2, 1)) := supply_row_7 (2, 1)
theorem supply_7_6 : type_of% (supply_row_7 (3, 0)) := supply_row_7 (3, 0)
theorem supply_7_7 : type_of% (supply_row_7 (3, 1)) := supply_row_7 (3, 1)
theorem supply_7_8 : type_of% (supply_row_7 (4, 0)) := supply_row_7 (4, 0)
theorem supply_7_9 : type_of% (supply_row_7 (4, 1)) := supply_row_7 (4, 1)
theorem supply_7_10 : type_of% (supply_row_7 (5, 0)) := supply_row_7 (5, 0)
theorem supply_7_11 : type_of% (supply_row_7 (5, 1)) := supply_row_7 (5, 1)
theorem supply_7_12 : type_of% (supply_row_7 (6, 0)) := supply_row_7 (6, 0)
theorem supply_7_13 : type_of% (supply_row_7 (6, 1)) := supply_row_7 (6, 1)
theorem supply_7_14 : type_of% (supply_row_7 (7, 0)) := supply_row_7 (7, 0)
theorem supply_7_15 : type_of% (supply_row_7 (7, 1)) := supply_row_7 (7, 1)
theorem supply_7_16 : type_of% (supply_row_7 (8, 0)) := supply_row_7 (8, 0)
theorem supply_7_17 : type_of% (supply_row_7 (8, 1)) := supply_row_7 (8, 1)
theorem supply_7_18 : type_of% (supply_row_7 (9, 0)) := supply_row_7 (9, 0)
theorem supply_7_19 : type_of% (supply_row_7 (9, 1)) := supply_row_7 (9, 1)

theorem supply_row_8 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 0) j =
      literalQ (4, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (4, 0)) j
theorem supply_8_0 : type_of% (supply_row_8 (0, 0)) := supply_row_8 (0, 0)
theorem supply_8_1 : type_of% (supply_row_8 (0, 1)) := supply_row_8 (0, 1)
theorem supply_8_2 : type_of% (supply_row_8 (1, 0)) := supply_row_8 (1, 0)
theorem supply_8_3 : type_of% (supply_row_8 (1, 1)) := supply_row_8 (1, 1)
theorem supply_8_4 : type_of% (supply_row_8 (2, 0)) := supply_row_8 (2, 0)
theorem supply_8_5 : type_of% (supply_row_8 (2, 1)) := supply_row_8 (2, 1)
theorem supply_8_6 : type_of% (supply_row_8 (3, 0)) := supply_row_8 (3, 0)
theorem supply_8_7 : type_of% (supply_row_8 (3, 1)) := supply_row_8 (3, 1)
theorem supply_8_8 : type_of% (supply_row_8 (4, 0)) := supply_row_8 (4, 0)
theorem supply_8_9 : type_of% (supply_row_8 (4, 1)) := supply_row_8 (4, 1)
theorem supply_8_10 : type_of% (supply_row_8 (5, 0)) := supply_row_8 (5, 0)
theorem supply_8_11 : type_of% (supply_row_8 (5, 1)) := supply_row_8 (5, 1)
theorem supply_8_12 : type_of% (supply_row_8 (6, 0)) := supply_row_8 (6, 0)
theorem supply_8_13 : type_of% (supply_row_8 (6, 1)) := supply_row_8 (6, 1)
theorem supply_8_14 : type_of% (supply_row_8 (7, 0)) := supply_row_8 (7, 0)
theorem supply_8_15 : type_of% (supply_row_8 (7, 1)) := supply_row_8 (7, 1)
theorem supply_8_16 : type_of% (supply_row_8 (8, 0)) := supply_row_8 (8, 0)
theorem supply_8_17 : type_of% (supply_row_8 (8, 1)) := supply_row_8 (8, 1)
theorem supply_8_18 : type_of% (supply_row_8 (9, 0)) := supply_row_8 (9, 0)
theorem supply_8_19 : type_of% (supply_row_8 (9, 1)) := supply_row_8 (9, 1)

theorem supply_row_9 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (4, 1) j =
      literalQ (4, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (4, 1)) j
theorem supply_9_0 : type_of% (supply_row_9 (0, 0)) := supply_row_9 (0, 0)
theorem supply_9_1 : type_of% (supply_row_9 (0, 1)) := supply_row_9 (0, 1)
theorem supply_9_2 : type_of% (supply_row_9 (1, 0)) := supply_row_9 (1, 0)
theorem supply_9_3 : type_of% (supply_row_9 (1, 1)) := supply_row_9 (1, 1)
theorem supply_9_4 : type_of% (supply_row_9 (2, 0)) := supply_row_9 (2, 0)
theorem supply_9_5 : type_of% (supply_row_9 (2, 1)) := supply_row_9 (2, 1)
theorem supply_9_6 : type_of% (supply_row_9 (3, 0)) := supply_row_9 (3, 0)
theorem supply_9_7 : type_of% (supply_row_9 (3, 1)) := supply_row_9 (3, 1)
theorem supply_9_8 : type_of% (supply_row_9 (4, 0)) := supply_row_9 (4, 0)
theorem supply_9_9 : type_of% (supply_row_9 (4, 1)) := supply_row_9 (4, 1)
theorem supply_9_10 : type_of% (supply_row_9 (5, 0)) := supply_row_9 (5, 0)
theorem supply_9_11 : type_of% (supply_row_9 (5, 1)) := supply_row_9 (5, 1)
theorem supply_9_12 : type_of% (supply_row_9 (6, 0)) := supply_row_9 (6, 0)
theorem supply_9_13 : type_of% (supply_row_9 (6, 1)) := supply_row_9 (6, 1)
theorem supply_9_14 : type_of% (supply_row_9 (7, 0)) := supply_row_9 (7, 0)
theorem supply_9_15 : type_of% (supply_row_9 (7, 1)) := supply_row_9 (7, 1)
theorem supply_9_16 : type_of% (supply_row_9 (8, 0)) := supply_row_9 (8, 0)
theorem supply_9_17 : type_of% (supply_row_9 (8, 1)) := supply_row_9 (8, 1)
theorem supply_9_18 : type_of% (supply_row_9 (9, 0)) := supply_row_9 (9, 0)
theorem supply_9_19 : type_of% (supply_row_9 (9, 1)) := supply_row_9 (9, 1)

theorem supply_row_10 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 0) j =
      literalQ (5, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (5, 0)) j
theorem supply_10_0 : type_of% (supply_row_10 (0, 0)) := supply_row_10 (0, 0)
theorem supply_10_1 : type_of% (supply_row_10 (0, 1)) := supply_row_10 (0, 1)
theorem supply_10_2 : type_of% (supply_row_10 (1, 0)) := supply_row_10 (1, 0)
theorem supply_10_3 : type_of% (supply_row_10 (1, 1)) := supply_row_10 (1, 1)
theorem supply_10_4 : type_of% (supply_row_10 (2, 0)) := supply_row_10 (2, 0)
theorem supply_10_5 : type_of% (supply_row_10 (2, 1)) := supply_row_10 (2, 1)
theorem supply_10_6 : type_of% (supply_row_10 (3, 0)) := supply_row_10 (3, 0)
theorem supply_10_7 : type_of% (supply_row_10 (3, 1)) := supply_row_10 (3, 1)
theorem supply_10_8 : type_of% (supply_row_10 (4, 0)) := supply_row_10 (4, 0)
theorem supply_10_9 : type_of% (supply_row_10 (4, 1)) := supply_row_10 (4, 1)
theorem supply_10_10 : type_of% (supply_row_10 (5, 0)) := supply_row_10 (5, 0)
theorem supply_10_11 : type_of% (supply_row_10 (5, 1)) := supply_row_10 (5, 1)
theorem supply_10_12 : type_of% (supply_row_10 (6, 0)) := supply_row_10 (6, 0)
theorem supply_10_13 : type_of% (supply_row_10 (6, 1)) := supply_row_10 (6, 1)
theorem supply_10_14 : type_of% (supply_row_10 (7, 0)) := supply_row_10 (7, 0)
theorem supply_10_15 : type_of% (supply_row_10 (7, 1)) := supply_row_10 (7, 1)
theorem supply_10_16 : type_of% (supply_row_10 (8, 0)) := supply_row_10 (8, 0)
theorem supply_10_17 : type_of% (supply_row_10 (8, 1)) := supply_row_10 (8, 1)
theorem supply_10_18 : type_of% (supply_row_10 (9, 0)) := supply_row_10 (9, 0)
theorem supply_10_19 : type_of% (supply_row_10 (9, 1)) := supply_row_10 (9, 1)

theorem supply_row_11 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (5, 1) j =
      literalQ (5, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (5, 1)) j
theorem supply_11_0 : type_of% (supply_row_11 (0, 0)) := supply_row_11 (0, 0)
theorem supply_11_1 : type_of% (supply_row_11 (0, 1)) := supply_row_11 (0, 1)
theorem supply_11_2 : type_of% (supply_row_11 (1, 0)) := supply_row_11 (1, 0)
theorem supply_11_3 : type_of% (supply_row_11 (1, 1)) := supply_row_11 (1, 1)
theorem supply_11_4 : type_of% (supply_row_11 (2, 0)) := supply_row_11 (2, 0)
theorem supply_11_5 : type_of% (supply_row_11 (2, 1)) := supply_row_11 (2, 1)
theorem supply_11_6 : type_of% (supply_row_11 (3, 0)) := supply_row_11 (3, 0)
theorem supply_11_7 : type_of% (supply_row_11 (3, 1)) := supply_row_11 (3, 1)
theorem supply_11_8 : type_of% (supply_row_11 (4, 0)) := supply_row_11 (4, 0)
theorem supply_11_9 : type_of% (supply_row_11 (4, 1)) := supply_row_11 (4, 1)
theorem supply_11_10 : type_of% (supply_row_11 (5, 0)) := supply_row_11 (5, 0)
theorem supply_11_11 : type_of% (supply_row_11 (5, 1)) := supply_row_11 (5, 1)
theorem supply_11_12 : type_of% (supply_row_11 (6, 0)) := supply_row_11 (6, 0)
theorem supply_11_13 : type_of% (supply_row_11 (6, 1)) := supply_row_11 (6, 1)
theorem supply_11_14 : type_of% (supply_row_11 (7, 0)) := supply_row_11 (7, 0)
theorem supply_11_15 : type_of% (supply_row_11 (7, 1)) := supply_row_11 (7, 1)
theorem supply_11_16 : type_of% (supply_row_11 (8, 0)) := supply_row_11 (8, 0)
theorem supply_11_17 : type_of% (supply_row_11 (8, 1)) := supply_row_11 (8, 1)
theorem supply_11_18 : type_of% (supply_row_11 (9, 0)) := supply_row_11 (9, 0)
theorem supply_11_19 : type_of% (supply_row_11 (9, 1)) := supply_row_11 (9, 1)

theorem supply_row_12 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 0) j =
      literalQ (6, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (6, 0)) j
theorem supply_12_0 : type_of% (supply_row_12 (0, 0)) := supply_row_12 (0, 0)
theorem supply_12_1 : type_of% (supply_row_12 (0, 1)) := supply_row_12 (0, 1)
theorem supply_12_2 : type_of% (supply_row_12 (1, 0)) := supply_row_12 (1, 0)
theorem supply_12_3 : type_of% (supply_row_12 (1, 1)) := supply_row_12 (1, 1)
theorem supply_12_4 : type_of% (supply_row_12 (2, 0)) := supply_row_12 (2, 0)
theorem supply_12_5 : type_of% (supply_row_12 (2, 1)) := supply_row_12 (2, 1)
theorem supply_12_6 : type_of% (supply_row_12 (3, 0)) := supply_row_12 (3, 0)
theorem supply_12_7 : type_of% (supply_row_12 (3, 1)) := supply_row_12 (3, 1)
theorem supply_12_8 : type_of% (supply_row_12 (4, 0)) := supply_row_12 (4, 0)
theorem supply_12_9 : type_of% (supply_row_12 (4, 1)) := supply_row_12 (4, 1)
theorem supply_12_10 : type_of% (supply_row_12 (5, 0)) := supply_row_12 (5, 0)
theorem supply_12_11 : type_of% (supply_row_12 (5, 1)) := supply_row_12 (5, 1)
theorem supply_12_12 : type_of% (supply_row_12 (6, 0)) := supply_row_12 (6, 0)
theorem supply_12_13 : type_of% (supply_row_12 (6, 1)) := supply_row_12 (6, 1)
theorem supply_12_14 : type_of% (supply_row_12 (7, 0)) := supply_row_12 (7, 0)
theorem supply_12_15 : type_of% (supply_row_12 (7, 1)) := supply_row_12 (7, 1)
theorem supply_12_16 : type_of% (supply_row_12 (8, 0)) := supply_row_12 (8, 0)
theorem supply_12_17 : type_of% (supply_row_12 (8, 1)) := supply_row_12 (8, 1)
theorem supply_12_18 : type_of% (supply_row_12 (9, 0)) := supply_row_12 (9, 0)
theorem supply_12_19 : type_of% (supply_row_12 (9, 1)) := supply_row_12 (9, 1)

theorem supply_row_13 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (6, 1) j =
      literalQ (6, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (6, 1)) j
theorem supply_13_0 : type_of% (supply_row_13 (0, 0)) := supply_row_13 (0, 0)
theorem supply_13_1 : type_of% (supply_row_13 (0, 1)) := supply_row_13 (0, 1)
theorem supply_13_2 : type_of% (supply_row_13 (1, 0)) := supply_row_13 (1, 0)
theorem supply_13_3 : type_of% (supply_row_13 (1, 1)) := supply_row_13 (1, 1)
theorem supply_13_4 : type_of% (supply_row_13 (2, 0)) := supply_row_13 (2, 0)
theorem supply_13_5 : type_of% (supply_row_13 (2, 1)) := supply_row_13 (2, 1)
theorem supply_13_6 : type_of% (supply_row_13 (3, 0)) := supply_row_13 (3, 0)
theorem supply_13_7 : type_of% (supply_row_13 (3, 1)) := supply_row_13 (3, 1)
theorem supply_13_8 : type_of% (supply_row_13 (4, 0)) := supply_row_13 (4, 0)
theorem supply_13_9 : type_of% (supply_row_13 (4, 1)) := supply_row_13 (4, 1)
theorem supply_13_10 : type_of% (supply_row_13 (5, 0)) := supply_row_13 (5, 0)
theorem supply_13_11 : type_of% (supply_row_13 (5, 1)) := supply_row_13 (5, 1)
theorem supply_13_12 : type_of% (supply_row_13 (6, 0)) := supply_row_13 (6, 0)
theorem supply_13_13 : type_of% (supply_row_13 (6, 1)) := supply_row_13 (6, 1)
theorem supply_13_14 : type_of% (supply_row_13 (7, 0)) := supply_row_13 (7, 0)
theorem supply_13_15 : type_of% (supply_row_13 (7, 1)) := supply_row_13 (7, 1)
theorem supply_13_16 : type_of% (supply_row_13 (8, 0)) := supply_row_13 (8, 0)
theorem supply_13_17 : type_of% (supply_row_13 (8, 1)) := supply_row_13 (8, 1)
theorem supply_13_18 : type_of% (supply_row_13 (9, 0)) := supply_row_13 (9, 0)
theorem supply_13_19 : type_of% (supply_row_13 (9, 1)) := supply_row_13 (9, 1)

theorem supply_row_14 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 0) j =
      literalQ (7, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (7, 0)) j
theorem supply_14_0 : type_of% (supply_row_14 (0, 0)) := supply_row_14 (0, 0)
theorem supply_14_1 : type_of% (supply_row_14 (0, 1)) := supply_row_14 (0, 1)
theorem supply_14_2 : type_of% (supply_row_14 (1, 0)) := supply_row_14 (1, 0)
theorem supply_14_3 : type_of% (supply_row_14 (1, 1)) := supply_row_14 (1, 1)
theorem supply_14_4 : type_of% (supply_row_14 (2, 0)) := supply_row_14 (2, 0)
theorem supply_14_5 : type_of% (supply_row_14 (2, 1)) := supply_row_14 (2, 1)
theorem supply_14_6 : type_of% (supply_row_14 (3, 0)) := supply_row_14 (3, 0)
theorem supply_14_7 : type_of% (supply_row_14 (3, 1)) := supply_row_14 (3, 1)
theorem supply_14_8 : type_of% (supply_row_14 (4, 0)) := supply_row_14 (4, 0)
theorem supply_14_9 : type_of% (supply_row_14 (4, 1)) := supply_row_14 (4, 1)
theorem supply_14_10 : type_of% (supply_row_14 (5, 0)) := supply_row_14 (5, 0)
theorem supply_14_11 : type_of% (supply_row_14 (5, 1)) := supply_row_14 (5, 1)
theorem supply_14_12 : type_of% (supply_row_14 (6, 0)) := supply_row_14 (6, 0)
theorem supply_14_13 : type_of% (supply_row_14 (6, 1)) := supply_row_14 (6, 1)
theorem supply_14_14 : type_of% (supply_row_14 (7, 0)) := supply_row_14 (7, 0)
theorem supply_14_15 : type_of% (supply_row_14 (7, 1)) := supply_row_14 (7, 1)
theorem supply_14_16 : type_of% (supply_row_14 (8, 0)) := supply_row_14 (8, 0)
theorem supply_14_17 : type_of% (supply_row_14 (8, 1)) := supply_row_14 (8, 1)
theorem supply_14_18 : type_of% (supply_row_14 (9, 0)) := supply_row_14 (9, 0)
theorem supply_14_19 : type_of% (supply_row_14 (9, 1)) := supply_row_14 (9, 1)

theorem supply_row_15 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (7, 1) j =
      literalQ (7, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (7, 1)) j
theorem supply_15_0 : type_of% (supply_row_15 (0, 0)) := supply_row_15 (0, 0)
theorem supply_15_1 : type_of% (supply_row_15 (0, 1)) := supply_row_15 (0, 1)
theorem supply_15_2 : type_of% (supply_row_15 (1, 0)) := supply_row_15 (1, 0)
theorem supply_15_3 : type_of% (supply_row_15 (1, 1)) := supply_row_15 (1, 1)
theorem supply_15_4 : type_of% (supply_row_15 (2, 0)) := supply_row_15 (2, 0)
theorem supply_15_5 : type_of% (supply_row_15 (2, 1)) := supply_row_15 (2, 1)
theorem supply_15_6 : type_of% (supply_row_15 (3, 0)) := supply_row_15 (3, 0)
theorem supply_15_7 : type_of% (supply_row_15 (3, 1)) := supply_row_15 (3, 1)
theorem supply_15_8 : type_of% (supply_row_15 (4, 0)) := supply_row_15 (4, 0)
theorem supply_15_9 : type_of% (supply_row_15 (4, 1)) := supply_row_15 (4, 1)
theorem supply_15_10 : type_of% (supply_row_15 (5, 0)) := supply_row_15 (5, 0)
theorem supply_15_11 : type_of% (supply_row_15 (5, 1)) := supply_row_15 (5, 1)
theorem supply_15_12 : type_of% (supply_row_15 (6, 0)) := supply_row_15 (6, 0)
theorem supply_15_13 : type_of% (supply_row_15 (6, 1)) := supply_row_15 (6, 1)
theorem supply_15_14 : type_of% (supply_row_15 (7, 0)) := supply_row_15 (7, 0)
theorem supply_15_15 : type_of% (supply_row_15 (7, 1)) := supply_row_15 (7, 1)
theorem supply_15_16 : type_of% (supply_row_15 (8, 0)) := supply_row_15 (8, 0)
theorem supply_15_17 : type_of% (supply_row_15 (8, 1)) := supply_row_15 (8, 1)
theorem supply_15_18 : type_of% (supply_row_15 (9, 0)) := supply_row_15 (9, 0)
theorem supply_15_19 : type_of% (supply_row_15 (9, 1)) := supply_row_15 (9, 1)

theorem supply_row_16 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 0) j =
      literalQ (8, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (8, 0)) j
theorem supply_16_0 : type_of% (supply_row_16 (0, 0)) := supply_row_16 (0, 0)
theorem supply_16_1 : type_of% (supply_row_16 (0, 1)) := supply_row_16 (0, 1)
theorem supply_16_2 : type_of% (supply_row_16 (1, 0)) := supply_row_16 (1, 0)
theorem supply_16_3 : type_of% (supply_row_16 (1, 1)) := supply_row_16 (1, 1)
theorem supply_16_4 : type_of% (supply_row_16 (2, 0)) := supply_row_16 (2, 0)
theorem supply_16_5 : type_of% (supply_row_16 (2, 1)) := supply_row_16 (2, 1)
theorem supply_16_6 : type_of% (supply_row_16 (3, 0)) := supply_row_16 (3, 0)
theorem supply_16_7 : type_of% (supply_row_16 (3, 1)) := supply_row_16 (3, 1)
theorem supply_16_8 : type_of% (supply_row_16 (4, 0)) := supply_row_16 (4, 0)
theorem supply_16_9 : type_of% (supply_row_16 (4, 1)) := supply_row_16 (4, 1)
theorem supply_16_10 : type_of% (supply_row_16 (5, 0)) := supply_row_16 (5, 0)
theorem supply_16_11 : type_of% (supply_row_16 (5, 1)) := supply_row_16 (5, 1)
theorem supply_16_12 : type_of% (supply_row_16 (6, 0)) := supply_row_16 (6, 0)
theorem supply_16_13 : type_of% (supply_row_16 (6, 1)) := supply_row_16 (6, 1)
theorem supply_16_14 : type_of% (supply_row_16 (7, 0)) := supply_row_16 (7, 0)
theorem supply_16_15 : type_of% (supply_row_16 (7, 1)) := supply_row_16 (7, 1)
theorem supply_16_16 : type_of% (supply_row_16 (8, 0)) := supply_row_16 (8, 0)
theorem supply_16_17 : type_of% (supply_row_16 (8, 1)) := supply_row_16 (8, 1)
theorem supply_16_18 : type_of% (supply_row_16 (9, 0)) := supply_row_16 (9, 0)
theorem supply_16_19 : type_of% (supply_row_16 (9, 1)) := supply_row_16 (9, 1)

theorem supply_row_17 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (8, 1) j =
      literalQ (8, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (8, 1)) j
theorem supply_17_0 : type_of% (supply_row_17 (0, 0)) := supply_row_17 (0, 0)
theorem supply_17_1 : type_of% (supply_row_17 (0, 1)) := supply_row_17 (0, 1)
theorem supply_17_2 : type_of% (supply_row_17 (1, 0)) := supply_row_17 (1, 0)
theorem supply_17_3 : type_of% (supply_row_17 (1, 1)) := supply_row_17 (1, 1)
theorem supply_17_4 : type_of% (supply_row_17 (2, 0)) := supply_row_17 (2, 0)
theorem supply_17_5 : type_of% (supply_row_17 (2, 1)) := supply_row_17 (2, 1)
theorem supply_17_6 : type_of% (supply_row_17 (3, 0)) := supply_row_17 (3, 0)
theorem supply_17_7 : type_of% (supply_row_17 (3, 1)) := supply_row_17 (3, 1)
theorem supply_17_8 : type_of% (supply_row_17 (4, 0)) := supply_row_17 (4, 0)
theorem supply_17_9 : type_of% (supply_row_17 (4, 1)) := supply_row_17 (4, 1)
theorem supply_17_10 : type_of% (supply_row_17 (5, 0)) := supply_row_17 (5, 0)
theorem supply_17_11 : type_of% (supply_row_17 (5, 1)) := supply_row_17 (5, 1)
theorem supply_17_12 : type_of% (supply_row_17 (6, 0)) := supply_row_17 (6, 0)
theorem supply_17_13 : type_of% (supply_row_17 (6, 1)) := supply_row_17 (6, 1)
theorem supply_17_14 : type_of% (supply_row_17 (7, 0)) := supply_row_17 (7, 0)
theorem supply_17_15 : type_of% (supply_row_17 (7, 1)) := supply_row_17 (7, 1)
theorem supply_17_16 : type_of% (supply_row_17 (8, 0)) := supply_row_17 (8, 0)
theorem supply_17_17 : type_of% (supply_row_17 (8, 1)) := supply_row_17 (8, 1)
theorem supply_17_18 : type_of% (supply_row_17 (9, 0)) := supply_row_17 (9, 0)
theorem supply_17_19 : type_of% (supply_row_17 (9, 1)) := supply_row_17 (9, 1)

theorem supply_row_18 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 0) j =
      literalQ (9, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (9, 0)) j
theorem supply_18_0 : type_of% (supply_row_18 (0, 0)) := supply_row_18 (0, 0)
theorem supply_18_1 : type_of% (supply_row_18 (0, 1)) := supply_row_18 (0, 1)
theorem supply_18_2 : type_of% (supply_row_18 (1, 0)) := supply_row_18 (1, 0)
theorem supply_18_3 : type_of% (supply_row_18 (1, 1)) := supply_row_18 (1, 1)
theorem supply_18_4 : type_of% (supply_row_18 (2, 0)) := supply_row_18 (2, 0)
theorem supply_18_5 : type_of% (supply_row_18 (2, 1)) := supply_row_18 (2, 1)
theorem supply_18_6 : type_of% (supply_row_18 (3, 0)) := supply_row_18 (3, 0)
theorem supply_18_7 : type_of% (supply_row_18 (3, 1)) := supply_row_18 (3, 1)
theorem supply_18_8 : type_of% (supply_row_18 (4, 0)) := supply_row_18 (4, 0)
theorem supply_18_9 : type_of% (supply_row_18 (4, 1)) := supply_row_18 (4, 1)
theorem supply_18_10 : type_of% (supply_row_18 (5, 0)) := supply_row_18 (5, 0)
theorem supply_18_11 : type_of% (supply_row_18 (5, 1)) := supply_row_18 (5, 1)
theorem supply_18_12 : type_of% (supply_row_18 (6, 0)) := supply_row_18 (6, 0)
theorem supply_18_13 : type_of% (supply_row_18 (6, 1)) := supply_row_18 (6, 1)
theorem supply_18_14 : type_of% (supply_row_18 (7, 0)) := supply_row_18 (7, 0)
theorem supply_18_15 : type_of% (supply_row_18 (7, 1)) := supply_row_18 (7, 1)
theorem supply_18_16 : type_of% (supply_row_18 (8, 0)) := supply_row_18 (8, 0)
theorem supply_18_17 : type_of% (supply_row_18 (8, 1)) := supply_row_18 (8, 1)
theorem supply_18_18 : type_of% (supply_row_18 (9, 0)) := supply_row_18 (9, 0)
theorem supply_18_19 : type_of% (supply_row_18 (9, 1)) := supply_row_18 (9, 1)

theorem supply_row_19 (j : Fin 10 × Fin 2) :
    supplyMatrix caseFour (endpointGamma caseFour .lower) (9, 1) j =
      literalQ (9, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (9, 1)) j
theorem supply_19_0 : type_of% (supply_row_19 (0, 0)) := supply_row_19 (0, 0)
theorem supply_19_1 : type_of% (supply_row_19 (0, 1)) := supply_row_19 (0, 1)
theorem supply_19_2 : type_of% (supply_row_19 (1, 0)) := supply_row_19 (1, 0)
theorem supply_19_3 : type_of% (supply_row_19 (1, 1)) := supply_row_19 (1, 1)
theorem supply_19_4 : type_of% (supply_row_19 (2, 0)) := supply_row_19 (2, 0)
theorem supply_19_5 : type_of% (supply_row_19 (2, 1)) := supply_row_19 (2, 1)
theorem supply_19_6 : type_of% (supply_row_19 (3, 0)) := supply_row_19 (3, 0)
theorem supply_19_7 : type_of% (supply_row_19 (3, 1)) := supply_row_19 (3, 1)
theorem supply_19_8 : type_of% (supply_row_19 (4, 0)) := supply_row_19 (4, 0)
theorem supply_19_9 : type_of% (supply_row_19 (4, 1)) := supply_row_19 (4, 1)
theorem supply_19_10 : type_of% (supply_row_19 (5, 0)) := supply_row_19 (5, 0)
theorem supply_19_11 : type_of% (supply_row_19 (5, 1)) := supply_row_19 (5, 1)
theorem supply_19_12 : type_of% (supply_row_19 (6, 0)) := supply_row_19 (6, 0)
theorem supply_19_13 : type_of% (supply_row_19 (6, 1)) := supply_row_19 (6, 1)
theorem supply_19_14 : type_of% (supply_row_19 (7, 0)) := supply_row_19 (7, 0)
theorem supply_19_15 : type_of% (supply_row_19 (7, 1)) := supply_row_19 (7, 1)
theorem supply_19_16 : type_of% (supply_row_19 (8, 0)) := supply_row_19 (8, 0)
theorem supply_19_17 : type_of% (supply_row_19 (8, 1)) := supply_row_19 (8, 1)
theorem supply_19_18 : type_of% (supply_row_19 (9, 0)) := supply_row_19 (9, 0)
theorem supply_19_19 : type_of% (supply_row_19 (9, 1)) := supply_row_19 (9, 1)

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the lower endpoint `17/10` of the memory-six certificate, every entry of the
exact rational supply table agrees with the matrix reconstructed from the supply quadratic form. -/
theorem supplyMatrix_eq_literalQ :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) = literalQ := by
  apply Matrix.ext
  simp_rw [supplyMatrix_factored]
  admm_decide_entries

theorem supply_row_0 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 0) j =
      literalQ (0, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (0, 0)) j
theorem supply_0_0 : type_of% (supply_row_0 (0, 0)) := supply_row_0 (0, 0)
theorem supply_0_1 : type_of% (supply_row_0 (0, 1)) := supply_row_0 (0, 1)
theorem supply_0_2 : type_of% (supply_row_0 (1, 0)) := supply_row_0 (1, 0)
theorem supply_0_3 : type_of% (supply_row_0 (1, 1)) := supply_row_0 (1, 1)
theorem supply_0_4 : type_of% (supply_row_0 (2, 0)) := supply_row_0 (2, 0)
theorem supply_0_5 : type_of% (supply_row_0 (2, 1)) := supply_row_0 (2, 1)
theorem supply_0_6 : type_of% (supply_row_0 (3, 0)) := supply_row_0 (3, 0)
theorem supply_0_7 : type_of% (supply_row_0 (3, 1)) := supply_row_0 (3, 1)
theorem supply_0_8 : type_of% (supply_row_0 (4, 0)) := supply_row_0 (4, 0)
theorem supply_0_9 : type_of% (supply_row_0 (4, 1)) := supply_row_0 (4, 1)
theorem supply_0_10 : type_of% (supply_row_0 (5, 0)) := supply_row_0 (5, 0)
theorem supply_0_11 : type_of% (supply_row_0 (5, 1)) := supply_row_0 (5, 1)
theorem supply_0_12 : type_of% (supply_row_0 (6, 0)) := supply_row_0 (6, 0)
theorem supply_0_13 : type_of% (supply_row_0 (6, 1)) := supply_row_0 (6, 1)
theorem supply_0_14 : type_of% (supply_row_0 (7, 0)) := supply_row_0 (7, 0)
theorem supply_0_15 : type_of% (supply_row_0 (7, 1)) := supply_row_0 (7, 1)

theorem supply_row_1 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (0, 1) j =
      literalQ (0, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (0, 1)) j
theorem supply_1_0 : type_of% (supply_row_1 (0, 0)) := supply_row_1 (0, 0)
theorem supply_1_1 : type_of% (supply_row_1 (0, 1)) := supply_row_1 (0, 1)
theorem supply_1_2 : type_of% (supply_row_1 (1, 0)) := supply_row_1 (1, 0)
theorem supply_1_3 : type_of% (supply_row_1 (1, 1)) := supply_row_1 (1, 1)
theorem supply_1_4 : type_of% (supply_row_1 (2, 0)) := supply_row_1 (2, 0)
theorem supply_1_5 : type_of% (supply_row_1 (2, 1)) := supply_row_1 (2, 1)
theorem supply_1_6 : type_of% (supply_row_1 (3, 0)) := supply_row_1 (3, 0)
theorem supply_1_7 : type_of% (supply_row_1 (3, 1)) := supply_row_1 (3, 1)
theorem supply_1_8 : type_of% (supply_row_1 (4, 0)) := supply_row_1 (4, 0)
theorem supply_1_9 : type_of% (supply_row_1 (4, 1)) := supply_row_1 (4, 1)
theorem supply_1_10 : type_of% (supply_row_1 (5, 0)) := supply_row_1 (5, 0)
theorem supply_1_11 : type_of% (supply_row_1 (5, 1)) := supply_row_1 (5, 1)
theorem supply_1_12 : type_of% (supply_row_1 (6, 0)) := supply_row_1 (6, 0)
theorem supply_1_13 : type_of% (supply_row_1 (6, 1)) := supply_row_1 (6, 1)
theorem supply_1_14 : type_of% (supply_row_1 (7, 0)) := supply_row_1 (7, 0)
theorem supply_1_15 : type_of% (supply_row_1 (7, 1)) := supply_row_1 (7, 1)

theorem supply_row_2 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 0) j =
      literalQ (1, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (1, 0)) j
theorem supply_2_0 : type_of% (supply_row_2 (0, 0)) := supply_row_2 (0, 0)
theorem supply_2_1 : type_of% (supply_row_2 (0, 1)) := supply_row_2 (0, 1)
theorem supply_2_2 : type_of% (supply_row_2 (1, 0)) := supply_row_2 (1, 0)
theorem supply_2_3 : type_of% (supply_row_2 (1, 1)) := supply_row_2 (1, 1)
theorem supply_2_4 : type_of% (supply_row_2 (2, 0)) := supply_row_2 (2, 0)
theorem supply_2_5 : type_of% (supply_row_2 (2, 1)) := supply_row_2 (2, 1)
theorem supply_2_6 : type_of% (supply_row_2 (3, 0)) := supply_row_2 (3, 0)
theorem supply_2_7 : type_of% (supply_row_2 (3, 1)) := supply_row_2 (3, 1)
theorem supply_2_8 : type_of% (supply_row_2 (4, 0)) := supply_row_2 (4, 0)
theorem supply_2_9 : type_of% (supply_row_2 (4, 1)) := supply_row_2 (4, 1)
theorem supply_2_10 : type_of% (supply_row_2 (5, 0)) := supply_row_2 (5, 0)
theorem supply_2_11 : type_of% (supply_row_2 (5, 1)) := supply_row_2 (5, 1)
theorem supply_2_12 : type_of% (supply_row_2 (6, 0)) := supply_row_2 (6, 0)
theorem supply_2_13 : type_of% (supply_row_2 (6, 1)) := supply_row_2 (6, 1)
theorem supply_2_14 : type_of% (supply_row_2 (7, 0)) := supply_row_2 (7, 0)
theorem supply_2_15 : type_of% (supply_row_2 (7, 1)) := supply_row_2 (7, 1)

theorem supply_row_3 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (1, 1) j =
      literalQ (1, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (1, 1)) j
theorem supply_3_0 : type_of% (supply_row_3 (0, 0)) := supply_row_3 (0, 0)
theorem supply_3_1 : type_of% (supply_row_3 (0, 1)) := supply_row_3 (0, 1)
theorem supply_3_2 : type_of% (supply_row_3 (1, 0)) := supply_row_3 (1, 0)
theorem supply_3_3 : type_of% (supply_row_3 (1, 1)) := supply_row_3 (1, 1)
theorem supply_3_4 : type_of% (supply_row_3 (2, 0)) := supply_row_3 (2, 0)
theorem supply_3_5 : type_of% (supply_row_3 (2, 1)) := supply_row_3 (2, 1)
theorem supply_3_6 : type_of% (supply_row_3 (3, 0)) := supply_row_3 (3, 0)
theorem supply_3_7 : type_of% (supply_row_3 (3, 1)) := supply_row_3 (3, 1)
theorem supply_3_8 : type_of% (supply_row_3 (4, 0)) := supply_row_3 (4, 0)
theorem supply_3_9 : type_of% (supply_row_3 (4, 1)) := supply_row_3 (4, 1)
theorem supply_3_10 : type_of% (supply_row_3 (5, 0)) := supply_row_3 (5, 0)
theorem supply_3_11 : type_of% (supply_row_3 (5, 1)) := supply_row_3 (5, 1)
theorem supply_3_12 : type_of% (supply_row_3 (6, 0)) := supply_row_3 (6, 0)
theorem supply_3_13 : type_of% (supply_row_3 (6, 1)) := supply_row_3 (6, 1)
theorem supply_3_14 : type_of% (supply_row_3 (7, 0)) := supply_row_3 (7, 0)
theorem supply_3_15 : type_of% (supply_row_3 (7, 1)) := supply_row_3 (7, 1)

theorem supply_row_4 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 0) j =
      literalQ (2, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (2, 0)) j
theorem supply_4_0 : type_of% (supply_row_4 (0, 0)) := supply_row_4 (0, 0)
theorem supply_4_1 : type_of% (supply_row_4 (0, 1)) := supply_row_4 (0, 1)
theorem supply_4_2 : type_of% (supply_row_4 (1, 0)) := supply_row_4 (1, 0)
theorem supply_4_3 : type_of% (supply_row_4 (1, 1)) := supply_row_4 (1, 1)
theorem supply_4_4 : type_of% (supply_row_4 (2, 0)) := supply_row_4 (2, 0)
theorem supply_4_5 : type_of% (supply_row_4 (2, 1)) := supply_row_4 (2, 1)
theorem supply_4_6 : type_of% (supply_row_4 (3, 0)) := supply_row_4 (3, 0)
theorem supply_4_7 : type_of% (supply_row_4 (3, 1)) := supply_row_4 (3, 1)
theorem supply_4_8 : type_of% (supply_row_4 (4, 0)) := supply_row_4 (4, 0)
theorem supply_4_9 : type_of% (supply_row_4 (4, 1)) := supply_row_4 (4, 1)
theorem supply_4_10 : type_of% (supply_row_4 (5, 0)) := supply_row_4 (5, 0)
theorem supply_4_11 : type_of% (supply_row_4 (5, 1)) := supply_row_4 (5, 1)
theorem supply_4_12 : type_of% (supply_row_4 (6, 0)) := supply_row_4 (6, 0)
theorem supply_4_13 : type_of% (supply_row_4 (6, 1)) := supply_row_4 (6, 1)
theorem supply_4_14 : type_of% (supply_row_4 (7, 0)) := supply_row_4 (7, 0)
theorem supply_4_15 : type_of% (supply_row_4 (7, 1)) := supply_row_4 (7, 1)

theorem supply_row_5 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (2, 1) j =
      literalQ (2, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (2, 1)) j
theorem supply_5_0 : type_of% (supply_row_5 (0, 0)) := supply_row_5 (0, 0)
theorem supply_5_1 : type_of% (supply_row_5 (0, 1)) := supply_row_5 (0, 1)
theorem supply_5_2 : type_of% (supply_row_5 (1, 0)) := supply_row_5 (1, 0)
theorem supply_5_3 : type_of% (supply_row_5 (1, 1)) := supply_row_5 (1, 1)
theorem supply_5_4 : type_of% (supply_row_5 (2, 0)) := supply_row_5 (2, 0)
theorem supply_5_5 : type_of% (supply_row_5 (2, 1)) := supply_row_5 (2, 1)
theorem supply_5_6 : type_of% (supply_row_5 (3, 0)) := supply_row_5 (3, 0)
theorem supply_5_7 : type_of% (supply_row_5 (3, 1)) := supply_row_5 (3, 1)
theorem supply_5_8 : type_of% (supply_row_5 (4, 0)) := supply_row_5 (4, 0)
theorem supply_5_9 : type_of% (supply_row_5 (4, 1)) := supply_row_5 (4, 1)
theorem supply_5_10 : type_of% (supply_row_5 (5, 0)) := supply_row_5 (5, 0)
theorem supply_5_11 : type_of% (supply_row_5 (5, 1)) := supply_row_5 (5, 1)
theorem supply_5_12 : type_of% (supply_row_5 (6, 0)) := supply_row_5 (6, 0)
theorem supply_5_13 : type_of% (supply_row_5 (6, 1)) := supply_row_5 (6, 1)
theorem supply_5_14 : type_of% (supply_row_5 (7, 0)) := supply_row_5 (7, 0)
theorem supply_5_15 : type_of% (supply_row_5 (7, 1)) := supply_row_5 (7, 1)

theorem supply_row_6 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 0) j =
      literalQ (3, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (3, 0)) j
theorem supply_6_0 : type_of% (supply_row_6 (0, 0)) := supply_row_6 (0, 0)
theorem supply_6_1 : type_of% (supply_row_6 (0, 1)) := supply_row_6 (0, 1)
theorem supply_6_2 : type_of% (supply_row_6 (1, 0)) := supply_row_6 (1, 0)
theorem supply_6_3 : type_of% (supply_row_6 (1, 1)) := supply_row_6 (1, 1)
theorem supply_6_4 : type_of% (supply_row_6 (2, 0)) := supply_row_6 (2, 0)
theorem supply_6_5 : type_of% (supply_row_6 (2, 1)) := supply_row_6 (2, 1)
theorem supply_6_6 : type_of% (supply_row_6 (3, 0)) := supply_row_6 (3, 0)
theorem supply_6_7 : type_of% (supply_row_6 (3, 1)) := supply_row_6 (3, 1)
theorem supply_6_8 : type_of% (supply_row_6 (4, 0)) := supply_row_6 (4, 0)
theorem supply_6_9 : type_of% (supply_row_6 (4, 1)) := supply_row_6 (4, 1)
theorem supply_6_10 : type_of% (supply_row_6 (5, 0)) := supply_row_6 (5, 0)
theorem supply_6_11 : type_of% (supply_row_6 (5, 1)) := supply_row_6 (5, 1)
theorem supply_6_12 : type_of% (supply_row_6 (6, 0)) := supply_row_6 (6, 0)
theorem supply_6_13 : type_of% (supply_row_6 (6, 1)) := supply_row_6 (6, 1)
theorem supply_6_14 : type_of% (supply_row_6 (7, 0)) := supply_row_6 (7, 0)
theorem supply_6_15 : type_of% (supply_row_6 (7, 1)) := supply_row_6 (7, 1)

theorem supply_row_7 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (3, 1) j =
      literalQ (3, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (3, 1)) j
theorem supply_7_0 : type_of% (supply_row_7 (0, 0)) := supply_row_7 (0, 0)
theorem supply_7_1 : type_of% (supply_row_7 (0, 1)) := supply_row_7 (0, 1)
theorem supply_7_2 : type_of% (supply_row_7 (1, 0)) := supply_row_7 (1, 0)
theorem supply_7_3 : type_of% (supply_row_7 (1, 1)) := supply_row_7 (1, 1)
theorem supply_7_4 : type_of% (supply_row_7 (2, 0)) := supply_row_7 (2, 0)
theorem supply_7_5 : type_of% (supply_row_7 (2, 1)) := supply_row_7 (2, 1)
theorem supply_7_6 : type_of% (supply_row_7 (3, 0)) := supply_row_7 (3, 0)
theorem supply_7_7 : type_of% (supply_row_7 (3, 1)) := supply_row_7 (3, 1)
theorem supply_7_8 : type_of% (supply_row_7 (4, 0)) := supply_row_7 (4, 0)
theorem supply_7_9 : type_of% (supply_row_7 (4, 1)) := supply_row_7 (4, 1)
theorem supply_7_10 : type_of% (supply_row_7 (5, 0)) := supply_row_7 (5, 0)
theorem supply_7_11 : type_of% (supply_row_7 (5, 1)) := supply_row_7 (5, 1)
theorem supply_7_12 : type_of% (supply_row_7 (6, 0)) := supply_row_7 (6, 0)
theorem supply_7_13 : type_of% (supply_row_7 (6, 1)) := supply_row_7 (6, 1)
theorem supply_7_14 : type_of% (supply_row_7 (7, 0)) := supply_row_7 (7, 0)
theorem supply_7_15 : type_of% (supply_row_7 (7, 1)) := supply_row_7 (7, 1)

theorem supply_row_8 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 0) j =
      literalQ (4, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (4, 0)) j
theorem supply_8_0 : type_of% (supply_row_8 (0, 0)) := supply_row_8 (0, 0)
theorem supply_8_1 : type_of% (supply_row_8 (0, 1)) := supply_row_8 (0, 1)
theorem supply_8_2 : type_of% (supply_row_8 (1, 0)) := supply_row_8 (1, 0)
theorem supply_8_3 : type_of% (supply_row_8 (1, 1)) := supply_row_8 (1, 1)
theorem supply_8_4 : type_of% (supply_row_8 (2, 0)) := supply_row_8 (2, 0)
theorem supply_8_5 : type_of% (supply_row_8 (2, 1)) := supply_row_8 (2, 1)
theorem supply_8_6 : type_of% (supply_row_8 (3, 0)) := supply_row_8 (3, 0)
theorem supply_8_7 : type_of% (supply_row_8 (3, 1)) := supply_row_8 (3, 1)
theorem supply_8_8 : type_of% (supply_row_8 (4, 0)) := supply_row_8 (4, 0)
theorem supply_8_9 : type_of% (supply_row_8 (4, 1)) := supply_row_8 (4, 1)
theorem supply_8_10 : type_of% (supply_row_8 (5, 0)) := supply_row_8 (5, 0)
theorem supply_8_11 : type_of% (supply_row_8 (5, 1)) := supply_row_8 (5, 1)
theorem supply_8_12 : type_of% (supply_row_8 (6, 0)) := supply_row_8 (6, 0)
theorem supply_8_13 : type_of% (supply_row_8 (6, 1)) := supply_row_8 (6, 1)
theorem supply_8_14 : type_of% (supply_row_8 (7, 0)) := supply_row_8 (7, 0)
theorem supply_8_15 : type_of% (supply_row_8 (7, 1)) := supply_row_8 (7, 1)

theorem supply_row_9 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (4, 1) j =
      literalQ (4, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (4, 1)) j
theorem supply_9_0 : type_of% (supply_row_9 (0, 0)) := supply_row_9 (0, 0)
theorem supply_9_1 : type_of% (supply_row_9 (0, 1)) := supply_row_9 (0, 1)
theorem supply_9_2 : type_of% (supply_row_9 (1, 0)) := supply_row_9 (1, 0)
theorem supply_9_3 : type_of% (supply_row_9 (1, 1)) := supply_row_9 (1, 1)
theorem supply_9_4 : type_of% (supply_row_9 (2, 0)) := supply_row_9 (2, 0)
theorem supply_9_5 : type_of% (supply_row_9 (2, 1)) := supply_row_9 (2, 1)
theorem supply_9_6 : type_of% (supply_row_9 (3, 0)) := supply_row_9 (3, 0)
theorem supply_9_7 : type_of% (supply_row_9 (3, 1)) := supply_row_9 (3, 1)
theorem supply_9_8 : type_of% (supply_row_9 (4, 0)) := supply_row_9 (4, 0)
theorem supply_9_9 : type_of% (supply_row_9 (4, 1)) := supply_row_9 (4, 1)
theorem supply_9_10 : type_of% (supply_row_9 (5, 0)) := supply_row_9 (5, 0)
theorem supply_9_11 : type_of% (supply_row_9 (5, 1)) := supply_row_9 (5, 1)
theorem supply_9_12 : type_of% (supply_row_9 (6, 0)) := supply_row_9 (6, 0)
theorem supply_9_13 : type_of% (supply_row_9 (6, 1)) := supply_row_9 (6, 1)
theorem supply_9_14 : type_of% (supply_row_9 (7, 0)) := supply_row_9 (7, 0)
theorem supply_9_15 : type_of% (supply_row_9 (7, 1)) := supply_row_9 (7, 1)

theorem supply_row_10 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 0) j =
      literalQ (5, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (5, 0)) j
theorem supply_10_0 : type_of% (supply_row_10 (0, 0)) := supply_row_10 (0, 0)
theorem supply_10_1 : type_of% (supply_row_10 (0, 1)) := supply_row_10 (0, 1)
theorem supply_10_2 : type_of% (supply_row_10 (1, 0)) := supply_row_10 (1, 0)
theorem supply_10_3 : type_of% (supply_row_10 (1, 1)) := supply_row_10 (1, 1)
theorem supply_10_4 : type_of% (supply_row_10 (2, 0)) := supply_row_10 (2, 0)
theorem supply_10_5 : type_of% (supply_row_10 (2, 1)) := supply_row_10 (2, 1)
theorem supply_10_6 : type_of% (supply_row_10 (3, 0)) := supply_row_10 (3, 0)
theorem supply_10_7 : type_of% (supply_row_10 (3, 1)) := supply_row_10 (3, 1)
theorem supply_10_8 : type_of% (supply_row_10 (4, 0)) := supply_row_10 (4, 0)
theorem supply_10_9 : type_of% (supply_row_10 (4, 1)) := supply_row_10 (4, 1)
theorem supply_10_10 : type_of% (supply_row_10 (5, 0)) := supply_row_10 (5, 0)
theorem supply_10_11 : type_of% (supply_row_10 (5, 1)) := supply_row_10 (5, 1)
theorem supply_10_12 : type_of% (supply_row_10 (6, 0)) := supply_row_10 (6, 0)
theorem supply_10_13 : type_of% (supply_row_10 (6, 1)) := supply_row_10 (6, 1)
theorem supply_10_14 : type_of% (supply_row_10 (7, 0)) := supply_row_10 (7, 0)
theorem supply_10_15 : type_of% (supply_row_10 (7, 1)) := supply_row_10 (7, 1)

theorem supply_row_11 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (5, 1) j =
      literalQ (5, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (5, 1)) j
theorem supply_11_0 : type_of% (supply_row_11 (0, 0)) := supply_row_11 (0, 0)
theorem supply_11_1 : type_of% (supply_row_11 (0, 1)) := supply_row_11 (0, 1)
theorem supply_11_2 : type_of% (supply_row_11 (1, 0)) := supply_row_11 (1, 0)
theorem supply_11_3 : type_of% (supply_row_11 (1, 1)) := supply_row_11 (1, 1)
theorem supply_11_4 : type_of% (supply_row_11 (2, 0)) := supply_row_11 (2, 0)
theorem supply_11_5 : type_of% (supply_row_11 (2, 1)) := supply_row_11 (2, 1)
theorem supply_11_6 : type_of% (supply_row_11 (3, 0)) := supply_row_11 (3, 0)
theorem supply_11_7 : type_of% (supply_row_11 (3, 1)) := supply_row_11 (3, 1)
theorem supply_11_8 : type_of% (supply_row_11 (4, 0)) := supply_row_11 (4, 0)
theorem supply_11_9 : type_of% (supply_row_11 (4, 1)) := supply_row_11 (4, 1)
theorem supply_11_10 : type_of% (supply_row_11 (5, 0)) := supply_row_11 (5, 0)
theorem supply_11_11 : type_of% (supply_row_11 (5, 1)) := supply_row_11 (5, 1)
theorem supply_11_12 : type_of% (supply_row_11 (6, 0)) := supply_row_11 (6, 0)
theorem supply_11_13 : type_of% (supply_row_11 (6, 1)) := supply_row_11 (6, 1)
theorem supply_11_14 : type_of% (supply_row_11 (7, 0)) := supply_row_11 (7, 0)
theorem supply_11_15 : type_of% (supply_row_11 (7, 1)) := supply_row_11 (7, 1)

theorem supply_row_12 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 0) j =
      literalQ (6, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (6, 0)) j
theorem supply_12_0 : type_of% (supply_row_12 (0, 0)) := supply_row_12 (0, 0)
theorem supply_12_1 : type_of% (supply_row_12 (0, 1)) := supply_row_12 (0, 1)
theorem supply_12_2 : type_of% (supply_row_12 (1, 0)) := supply_row_12 (1, 0)
theorem supply_12_3 : type_of% (supply_row_12 (1, 1)) := supply_row_12 (1, 1)
theorem supply_12_4 : type_of% (supply_row_12 (2, 0)) := supply_row_12 (2, 0)
theorem supply_12_5 : type_of% (supply_row_12 (2, 1)) := supply_row_12 (2, 1)
theorem supply_12_6 : type_of% (supply_row_12 (3, 0)) := supply_row_12 (3, 0)
theorem supply_12_7 : type_of% (supply_row_12 (3, 1)) := supply_row_12 (3, 1)
theorem supply_12_8 : type_of% (supply_row_12 (4, 0)) := supply_row_12 (4, 0)
theorem supply_12_9 : type_of% (supply_row_12 (4, 1)) := supply_row_12 (4, 1)
theorem supply_12_10 : type_of% (supply_row_12 (5, 0)) := supply_row_12 (5, 0)
theorem supply_12_11 : type_of% (supply_row_12 (5, 1)) := supply_row_12 (5, 1)
theorem supply_12_12 : type_of% (supply_row_12 (6, 0)) := supply_row_12 (6, 0)
theorem supply_12_13 : type_of% (supply_row_12 (6, 1)) := supply_row_12 (6, 1)
theorem supply_12_14 : type_of% (supply_row_12 (7, 0)) := supply_row_12 (7, 0)
theorem supply_12_15 : type_of% (supply_row_12 (7, 1)) := supply_row_12 (7, 1)

theorem supply_row_13 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (6, 1) j =
      literalQ (6, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (6, 1)) j
theorem supply_13_0 : type_of% (supply_row_13 (0, 0)) := supply_row_13 (0, 0)
theorem supply_13_1 : type_of% (supply_row_13 (0, 1)) := supply_row_13 (0, 1)
theorem supply_13_2 : type_of% (supply_row_13 (1, 0)) := supply_row_13 (1, 0)
theorem supply_13_3 : type_of% (supply_row_13 (1, 1)) := supply_row_13 (1, 1)
theorem supply_13_4 : type_of% (supply_row_13 (2, 0)) := supply_row_13 (2, 0)
theorem supply_13_5 : type_of% (supply_row_13 (2, 1)) := supply_row_13 (2, 1)
theorem supply_13_6 : type_of% (supply_row_13 (3, 0)) := supply_row_13 (3, 0)
theorem supply_13_7 : type_of% (supply_row_13 (3, 1)) := supply_row_13 (3, 1)
theorem supply_13_8 : type_of% (supply_row_13 (4, 0)) := supply_row_13 (4, 0)
theorem supply_13_9 : type_of% (supply_row_13 (4, 1)) := supply_row_13 (4, 1)
theorem supply_13_10 : type_of% (supply_row_13 (5, 0)) := supply_row_13 (5, 0)
theorem supply_13_11 : type_of% (supply_row_13 (5, 1)) := supply_row_13 (5, 1)
theorem supply_13_12 : type_of% (supply_row_13 (6, 0)) := supply_row_13 (6, 0)
theorem supply_13_13 : type_of% (supply_row_13 (6, 1)) := supply_row_13 (6, 1)
theorem supply_13_14 : type_of% (supply_row_13 (7, 0)) := supply_row_13 (7, 0)
theorem supply_13_15 : type_of% (supply_row_13 (7, 1)) := supply_row_13 (7, 1)

theorem supply_row_14 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 0) j =
      literalQ (7, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (7, 0)) j
theorem supply_14_0 : type_of% (supply_row_14 (0, 0)) := supply_row_14 (0, 0)
theorem supply_14_1 : type_of% (supply_row_14 (0, 1)) := supply_row_14 (0, 1)
theorem supply_14_2 : type_of% (supply_row_14 (1, 0)) := supply_row_14 (1, 0)
theorem supply_14_3 : type_of% (supply_row_14 (1, 1)) := supply_row_14 (1, 1)
theorem supply_14_4 : type_of% (supply_row_14 (2, 0)) := supply_row_14 (2, 0)
theorem supply_14_5 : type_of% (supply_row_14 (2, 1)) := supply_row_14 (2, 1)
theorem supply_14_6 : type_of% (supply_row_14 (3, 0)) := supply_row_14 (3, 0)
theorem supply_14_7 : type_of% (supply_row_14 (3, 1)) := supply_row_14 (3, 1)
theorem supply_14_8 : type_of% (supply_row_14 (4, 0)) := supply_row_14 (4, 0)
theorem supply_14_9 : type_of% (supply_row_14 (4, 1)) := supply_row_14 (4, 1)
theorem supply_14_10 : type_of% (supply_row_14 (5, 0)) := supply_row_14 (5, 0)
theorem supply_14_11 : type_of% (supply_row_14 (5, 1)) := supply_row_14 (5, 1)
theorem supply_14_12 : type_of% (supply_row_14 (6, 0)) := supply_row_14 (6, 0)
theorem supply_14_13 : type_of% (supply_row_14 (6, 1)) := supply_row_14 (6, 1)
theorem supply_14_14 : type_of% (supply_row_14 (7, 0)) := supply_row_14 (7, 0)
theorem supply_14_15 : type_of% (supply_row_14 (7, 1)) := supply_row_14 (7, 1)

theorem supply_row_15 (j : Fin 8 × Fin 2) :
    supplyMatrix caseTwo (endpointGamma caseTwo .lower) (7, 1) j =
      literalQ (7, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq_literalQ (7, 1)) j
theorem supply_15_0 : type_of% (supply_row_15 (0, 0)) := supply_row_15 (0, 0)
theorem supply_15_1 : type_of% (supply_row_15 (0, 1)) := supply_row_15 (0, 1)
theorem supply_15_2 : type_of% (supply_row_15 (1, 0)) := supply_row_15 (1, 0)
theorem supply_15_3 : type_of% (supply_row_15 (1, 1)) := supply_row_15 (1, 1)
theorem supply_15_4 : type_of% (supply_row_15 (2, 0)) := supply_row_15 (2, 0)
theorem supply_15_5 : type_of% (supply_row_15 (2, 1)) := supply_row_15 (2, 1)
theorem supply_15_6 : type_of% (supply_row_15 (3, 0)) := supply_row_15 (3, 0)
theorem supply_15_7 : type_of% (supply_row_15 (3, 1)) := supply_row_15 (3, 1)
theorem supply_15_8 : type_of% (supply_row_15 (4, 0)) := supply_row_15 (4, 0)
theorem supply_15_9 : type_of% (supply_row_15 (4, 1)) := supply_row_15 (4, 1)
theorem supply_15_10 : type_of% (supply_row_15 (5, 0)) := supply_row_15 (5, 0)
theorem supply_15_11 : type_of% (supply_row_15 (5, 1)) := supply_row_15 (5, 1)
theorem supply_15_12 : type_of% (supply_row_15 (6, 0)) := supply_row_15 (6, 0)
theorem supply_15_13 : type_of% (supply_row_15 (6, 1)) := supply_row_15 (6, 1)
theorem supply_15_14 : type_of% (supply_row_15 (7, 0)) := supply_row_15 (7, 0)
theorem supply_15_15 : type_of% (supply_row_15 (7, 1)) := supply_row_15 (7, 1)

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The rational supply matrix reconstructed from the quadratic definition at the
memory-eight lower endpoint `187/100` agrees entrywise with the exact literal table. -/
theorem supplyMatrix_eq : supplyMatrix caseThree (endpointGamma caseThree .lower) = literalQ := by
  apply Matrix.ext
  simp_rw [supplyMatrix_factored]
  admm_decide_entries

theorem supply_row_0 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 0) j =
    literalQ (0, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (0, 0)) j
theorem supply_0_0 : type_of% (supply_row_0 (0, 0)) := supply_row_0 (0, 0)
theorem supply_0_1 : type_of% (supply_row_0 (0, 1)) := supply_row_0 (0, 1)
theorem supply_0_2 : type_of% (supply_row_0 (1, 0)) := supply_row_0 (1, 0)
theorem supply_0_3 : type_of% (supply_row_0 (1, 1)) := supply_row_0 (1, 1)
theorem supply_0_4 : type_of% (supply_row_0 (2, 0)) := supply_row_0 (2, 0)
theorem supply_0_5 : type_of% (supply_row_0 (2, 1)) := supply_row_0 (2, 1)
theorem supply_0_6 : type_of% (supply_row_0 (3, 0)) := supply_row_0 (3, 0)
theorem supply_0_7 : type_of% (supply_row_0 (3, 1)) := supply_row_0 (3, 1)
theorem supply_0_8 : type_of% (supply_row_0 (4, 0)) := supply_row_0 (4, 0)
theorem supply_0_9 : type_of% (supply_row_0 (4, 1)) := supply_row_0 (4, 1)
theorem supply_0_10 : type_of% (supply_row_0 (5, 0)) := supply_row_0 (5, 0)
theorem supply_0_11 : type_of% (supply_row_0 (5, 1)) := supply_row_0 (5, 1)
theorem supply_0_12 : type_of% (supply_row_0 (6, 0)) := supply_row_0 (6, 0)
theorem supply_0_13 : type_of% (supply_row_0 (6, 1)) := supply_row_0 (6, 1)
theorem supply_0_14 : type_of% (supply_row_0 (7, 0)) := supply_row_0 (7, 0)
theorem supply_0_15 : type_of% (supply_row_0 (7, 1)) := supply_row_0 (7, 1)
theorem supply_0_16 : type_of% (supply_row_0 (8, 0)) := supply_row_0 (8, 0)
theorem supply_0_17 : type_of% (supply_row_0 (8, 1)) := supply_row_0 (8, 1)
theorem supply_0_18 : type_of% (supply_row_0 (9, 0)) := supply_row_0 (9, 0)
theorem supply_0_19 : type_of% (supply_row_0 (9, 1)) := supply_row_0 (9, 1)

theorem supply_row_1 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (0, 1) j =
    literalQ (0, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (0, 1)) j
theorem supply_1_0 : type_of% (supply_row_1 (0, 0)) := supply_row_1 (0, 0)
theorem supply_1_1 : type_of% (supply_row_1 (0, 1)) := supply_row_1 (0, 1)
theorem supply_1_2 : type_of% (supply_row_1 (1, 0)) := supply_row_1 (1, 0)
theorem supply_1_3 : type_of% (supply_row_1 (1, 1)) := supply_row_1 (1, 1)
theorem supply_1_4 : type_of% (supply_row_1 (2, 0)) := supply_row_1 (2, 0)
theorem supply_1_5 : type_of% (supply_row_1 (2, 1)) := supply_row_1 (2, 1)
theorem supply_1_6 : type_of% (supply_row_1 (3, 0)) := supply_row_1 (3, 0)
theorem supply_1_7 : type_of% (supply_row_1 (3, 1)) := supply_row_1 (3, 1)
theorem supply_1_8 : type_of% (supply_row_1 (4, 0)) := supply_row_1 (4, 0)
theorem supply_1_9 : type_of% (supply_row_1 (4, 1)) := supply_row_1 (4, 1)
theorem supply_1_10 : type_of% (supply_row_1 (5, 0)) := supply_row_1 (5, 0)
theorem supply_1_11 : type_of% (supply_row_1 (5, 1)) := supply_row_1 (5, 1)
theorem supply_1_12 : type_of% (supply_row_1 (6, 0)) := supply_row_1 (6, 0)
theorem supply_1_13 : type_of% (supply_row_1 (6, 1)) := supply_row_1 (6, 1)
theorem supply_1_14 : type_of% (supply_row_1 (7, 0)) := supply_row_1 (7, 0)
theorem supply_1_15 : type_of% (supply_row_1 (7, 1)) := supply_row_1 (7, 1)
theorem supply_1_16 : type_of% (supply_row_1 (8, 0)) := supply_row_1 (8, 0)
theorem supply_1_17 : type_of% (supply_row_1 (8, 1)) := supply_row_1 (8, 1)
theorem supply_1_18 : type_of% (supply_row_1 (9, 0)) := supply_row_1 (9, 0)
theorem supply_1_19 : type_of% (supply_row_1 (9, 1)) := supply_row_1 (9, 1)

theorem supply_row_2 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 0) j =
    literalQ (1, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (1, 0)) j
theorem supply_2_0 : type_of% (supply_row_2 (0, 0)) := supply_row_2 (0, 0)
theorem supply_2_1 : type_of% (supply_row_2 (0, 1)) := supply_row_2 (0, 1)
theorem supply_2_2 : type_of% (supply_row_2 (1, 0)) := supply_row_2 (1, 0)
theorem supply_2_3 : type_of% (supply_row_2 (1, 1)) := supply_row_2 (1, 1)
theorem supply_2_4 : type_of% (supply_row_2 (2, 0)) := supply_row_2 (2, 0)
theorem supply_2_5 : type_of% (supply_row_2 (2, 1)) := supply_row_2 (2, 1)
theorem supply_2_6 : type_of% (supply_row_2 (3, 0)) := supply_row_2 (3, 0)
theorem supply_2_7 : type_of% (supply_row_2 (3, 1)) := supply_row_2 (3, 1)
theorem supply_2_8 : type_of% (supply_row_2 (4, 0)) := supply_row_2 (4, 0)
theorem supply_2_9 : type_of% (supply_row_2 (4, 1)) := supply_row_2 (4, 1)
theorem supply_2_10 : type_of% (supply_row_2 (5, 0)) := supply_row_2 (5, 0)
theorem supply_2_11 : type_of% (supply_row_2 (5, 1)) := supply_row_2 (5, 1)
theorem supply_2_12 : type_of% (supply_row_2 (6, 0)) := supply_row_2 (6, 0)
theorem supply_2_13 : type_of% (supply_row_2 (6, 1)) := supply_row_2 (6, 1)
theorem supply_2_14 : type_of% (supply_row_2 (7, 0)) := supply_row_2 (7, 0)
theorem supply_2_15 : type_of% (supply_row_2 (7, 1)) := supply_row_2 (7, 1)
theorem supply_2_16 : type_of% (supply_row_2 (8, 0)) := supply_row_2 (8, 0)
theorem supply_2_17 : type_of% (supply_row_2 (8, 1)) := supply_row_2 (8, 1)
theorem supply_2_18 : type_of% (supply_row_2 (9, 0)) := supply_row_2 (9, 0)
theorem supply_2_19 : type_of% (supply_row_2 (9, 1)) := supply_row_2 (9, 1)

theorem supply_row_3 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (1, 1) j =
    literalQ (1, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (1, 1)) j
theorem supply_3_0 : type_of% (supply_row_3 (0, 0)) := supply_row_3 (0, 0)
theorem supply_3_1 : type_of% (supply_row_3 (0, 1)) := supply_row_3 (0, 1)
theorem supply_3_2 : type_of% (supply_row_3 (1, 0)) := supply_row_3 (1, 0)
theorem supply_3_3 : type_of% (supply_row_3 (1, 1)) := supply_row_3 (1, 1)
theorem supply_3_4 : type_of% (supply_row_3 (2, 0)) := supply_row_3 (2, 0)
theorem supply_3_5 : type_of% (supply_row_3 (2, 1)) := supply_row_3 (2, 1)
theorem supply_3_6 : type_of% (supply_row_3 (3, 0)) := supply_row_3 (3, 0)
theorem supply_3_7 : type_of% (supply_row_3 (3, 1)) := supply_row_3 (3, 1)
theorem supply_3_8 : type_of% (supply_row_3 (4, 0)) := supply_row_3 (4, 0)
theorem supply_3_9 : type_of% (supply_row_3 (4, 1)) := supply_row_3 (4, 1)
theorem supply_3_10 : type_of% (supply_row_3 (5, 0)) := supply_row_3 (5, 0)
theorem supply_3_11 : type_of% (supply_row_3 (5, 1)) := supply_row_3 (5, 1)
theorem supply_3_12 : type_of% (supply_row_3 (6, 0)) := supply_row_3 (6, 0)
theorem supply_3_13 : type_of% (supply_row_3 (6, 1)) := supply_row_3 (6, 1)
theorem supply_3_14 : type_of% (supply_row_3 (7, 0)) := supply_row_3 (7, 0)
theorem supply_3_15 : type_of% (supply_row_3 (7, 1)) := supply_row_3 (7, 1)
theorem supply_3_16 : type_of% (supply_row_3 (8, 0)) := supply_row_3 (8, 0)
theorem supply_3_17 : type_of% (supply_row_3 (8, 1)) := supply_row_3 (8, 1)
theorem supply_3_18 : type_of% (supply_row_3 (9, 0)) := supply_row_3 (9, 0)
theorem supply_3_19 : type_of% (supply_row_3 (9, 1)) := supply_row_3 (9, 1)

theorem supply_row_4 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 0) j =
    literalQ (2, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (2, 0)) j
theorem supply_4_0 : type_of% (supply_row_4 (0, 0)) := supply_row_4 (0, 0)
theorem supply_4_1 : type_of% (supply_row_4 (0, 1)) := supply_row_4 (0, 1)
theorem supply_4_2 : type_of% (supply_row_4 (1, 0)) := supply_row_4 (1, 0)
theorem supply_4_3 : type_of% (supply_row_4 (1, 1)) := supply_row_4 (1, 1)
theorem supply_4_4 : type_of% (supply_row_4 (2, 0)) := supply_row_4 (2, 0)
theorem supply_4_5 : type_of% (supply_row_4 (2, 1)) := supply_row_4 (2, 1)
theorem supply_4_6 : type_of% (supply_row_4 (3, 0)) := supply_row_4 (3, 0)
theorem supply_4_7 : type_of% (supply_row_4 (3, 1)) := supply_row_4 (3, 1)
theorem supply_4_8 : type_of% (supply_row_4 (4, 0)) := supply_row_4 (4, 0)
theorem supply_4_9 : type_of% (supply_row_4 (4, 1)) := supply_row_4 (4, 1)
theorem supply_4_10 : type_of% (supply_row_4 (5, 0)) := supply_row_4 (5, 0)
theorem supply_4_11 : type_of% (supply_row_4 (5, 1)) := supply_row_4 (5, 1)
theorem supply_4_12 : type_of% (supply_row_4 (6, 0)) := supply_row_4 (6, 0)
theorem supply_4_13 : type_of% (supply_row_4 (6, 1)) := supply_row_4 (6, 1)
theorem supply_4_14 : type_of% (supply_row_4 (7, 0)) := supply_row_4 (7, 0)
theorem supply_4_15 : type_of% (supply_row_4 (7, 1)) := supply_row_4 (7, 1)
theorem supply_4_16 : type_of% (supply_row_4 (8, 0)) := supply_row_4 (8, 0)
theorem supply_4_17 : type_of% (supply_row_4 (8, 1)) := supply_row_4 (8, 1)
theorem supply_4_18 : type_of% (supply_row_4 (9, 0)) := supply_row_4 (9, 0)
theorem supply_4_19 : type_of% (supply_row_4 (9, 1)) := supply_row_4 (9, 1)

theorem supply_row_5 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (2, 1) j =
    literalQ (2, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (2, 1)) j
theorem supply_5_0 : type_of% (supply_row_5 (0, 0)) := supply_row_5 (0, 0)
theorem supply_5_1 : type_of% (supply_row_5 (0, 1)) := supply_row_5 (0, 1)
theorem supply_5_2 : type_of% (supply_row_5 (1, 0)) := supply_row_5 (1, 0)
theorem supply_5_3 : type_of% (supply_row_5 (1, 1)) := supply_row_5 (1, 1)
theorem supply_5_4 : type_of% (supply_row_5 (2, 0)) := supply_row_5 (2, 0)
theorem supply_5_5 : type_of% (supply_row_5 (2, 1)) := supply_row_5 (2, 1)
theorem supply_5_6 : type_of% (supply_row_5 (3, 0)) := supply_row_5 (3, 0)
theorem supply_5_7 : type_of% (supply_row_5 (3, 1)) := supply_row_5 (3, 1)
theorem supply_5_8 : type_of% (supply_row_5 (4, 0)) := supply_row_5 (4, 0)
theorem supply_5_9 : type_of% (supply_row_5 (4, 1)) := supply_row_5 (4, 1)
theorem supply_5_10 : type_of% (supply_row_5 (5, 0)) := supply_row_5 (5, 0)
theorem supply_5_11 : type_of% (supply_row_5 (5, 1)) := supply_row_5 (5, 1)
theorem supply_5_12 : type_of% (supply_row_5 (6, 0)) := supply_row_5 (6, 0)
theorem supply_5_13 : type_of% (supply_row_5 (6, 1)) := supply_row_5 (6, 1)
theorem supply_5_14 : type_of% (supply_row_5 (7, 0)) := supply_row_5 (7, 0)
theorem supply_5_15 : type_of% (supply_row_5 (7, 1)) := supply_row_5 (7, 1)
theorem supply_5_16 : type_of% (supply_row_5 (8, 0)) := supply_row_5 (8, 0)
theorem supply_5_17 : type_of% (supply_row_5 (8, 1)) := supply_row_5 (8, 1)
theorem supply_5_18 : type_of% (supply_row_5 (9, 0)) := supply_row_5 (9, 0)
theorem supply_5_19 : type_of% (supply_row_5 (9, 1)) := supply_row_5 (9, 1)

theorem supply_row_6 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 0) j =
    literalQ (3, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (3, 0)) j
theorem supply_6_0 : type_of% (supply_row_6 (0, 0)) := supply_row_6 (0, 0)
theorem supply_6_1 : type_of% (supply_row_6 (0, 1)) := supply_row_6 (0, 1)
theorem supply_6_2 : type_of% (supply_row_6 (1, 0)) := supply_row_6 (1, 0)
theorem supply_6_3 : type_of% (supply_row_6 (1, 1)) := supply_row_6 (1, 1)
theorem supply_6_4 : type_of% (supply_row_6 (2, 0)) := supply_row_6 (2, 0)
theorem supply_6_5 : type_of% (supply_row_6 (2, 1)) := supply_row_6 (2, 1)
theorem supply_6_6 : type_of% (supply_row_6 (3, 0)) := supply_row_6 (3, 0)
theorem supply_6_7 : type_of% (supply_row_6 (3, 1)) := supply_row_6 (3, 1)
theorem supply_6_8 : type_of% (supply_row_6 (4, 0)) := supply_row_6 (4, 0)
theorem supply_6_9 : type_of% (supply_row_6 (4, 1)) := supply_row_6 (4, 1)
theorem supply_6_10 : type_of% (supply_row_6 (5, 0)) := supply_row_6 (5, 0)
theorem supply_6_11 : type_of% (supply_row_6 (5, 1)) := supply_row_6 (5, 1)
theorem supply_6_12 : type_of% (supply_row_6 (6, 0)) := supply_row_6 (6, 0)
theorem supply_6_13 : type_of% (supply_row_6 (6, 1)) := supply_row_6 (6, 1)
theorem supply_6_14 : type_of% (supply_row_6 (7, 0)) := supply_row_6 (7, 0)
theorem supply_6_15 : type_of% (supply_row_6 (7, 1)) := supply_row_6 (7, 1)
theorem supply_6_16 : type_of% (supply_row_6 (8, 0)) := supply_row_6 (8, 0)
theorem supply_6_17 : type_of% (supply_row_6 (8, 1)) := supply_row_6 (8, 1)
theorem supply_6_18 : type_of% (supply_row_6 (9, 0)) := supply_row_6 (9, 0)
theorem supply_6_19 : type_of% (supply_row_6 (9, 1)) := supply_row_6 (9, 1)

theorem supply_row_7 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (3, 1) j =
    literalQ (3, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (3, 1)) j
theorem supply_7_0 : type_of% (supply_row_7 (0, 0)) := supply_row_7 (0, 0)
theorem supply_7_1 : type_of% (supply_row_7 (0, 1)) := supply_row_7 (0, 1)
theorem supply_7_2 : type_of% (supply_row_7 (1, 0)) := supply_row_7 (1, 0)
theorem supply_7_3 : type_of% (supply_row_7 (1, 1)) := supply_row_7 (1, 1)
theorem supply_7_4 : type_of% (supply_row_7 (2, 0)) := supply_row_7 (2, 0)
theorem supply_7_5 : type_of% (supply_row_7 (2, 1)) := supply_row_7 (2, 1)
theorem supply_7_6 : type_of% (supply_row_7 (3, 0)) := supply_row_7 (3, 0)
theorem supply_7_7 : type_of% (supply_row_7 (3, 1)) := supply_row_7 (3, 1)
theorem supply_7_8 : type_of% (supply_row_7 (4, 0)) := supply_row_7 (4, 0)
theorem supply_7_9 : type_of% (supply_row_7 (4, 1)) := supply_row_7 (4, 1)
theorem supply_7_10 : type_of% (supply_row_7 (5, 0)) := supply_row_7 (5, 0)
theorem supply_7_11 : type_of% (supply_row_7 (5, 1)) := supply_row_7 (5, 1)
theorem supply_7_12 : type_of% (supply_row_7 (6, 0)) := supply_row_7 (6, 0)
theorem supply_7_13 : type_of% (supply_row_7 (6, 1)) := supply_row_7 (6, 1)
theorem supply_7_14 : type_of% (supply_row_7 (7, 0)) := supply_row_7 (7, 0)
theorem supply_7_15 : type_of% (supply_row_7 (7, 1)) := supply_row_7 (7, 1)
theorem supply_7_16 : type_of% (supply_row_7 (8, 0)) := supply_row_7 (8, 0)
theorem supply_7_17 : type_of% (supply_row_7 (8, 1)) := supply_row_7 (8, 1)
theorem supply_7_18 : type_of% (supply_row_7 (9, 0)) := supply_row_7 (9, 0)
theorem supply_7_19 : type_of% (supply_row_7 (9, 1)) := supply_row_7 (9, 1)

theorem supply_row_8 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 0) j =
    literalQ (4, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (4, 0)) j
theorem supply_8_0 : type_of% (supply_row_8 (0, 0)) := supply_row_8 (0, 0)
theorem supply_8_1 : type_of% (supply_row_8 (0, 1)) := supply_row_8 (0, 1)
theorem supply_8_2 : type_of% (supply_row_8 (1, 0)) := supply_row_8 (1, 0)
theorem supply_8_3 : type_of% (supply_row_8 (1, 1)) := supply_row_8 (1, 1)
theorem supply_8_4 : type_of% (supply_row_8 (2, 0)) := supply_row_8 (2, 0)
theorem supply_8_5 : type_of% (supply_row_8 (2, 1)) := supply_row_8 (2, 1)
theorem supply_8_6 : type_of% (supply_row_8 (3, 0)) := supply_row_8 (3, 0)
theorem supply_8_7 : type_of% (supply_row_8 (3, 1)) := supply_row_8 (3, 1)
theorem supply_8_8 : type_of% (supply_row_8 (4, 0)) := supply_row_8 (4, 0)
theorem supply_8_9 : type_of% (supply_row_8 (4, 1)) := supply_row_8 (4, 1)
theorem supply_8_10 : type_of% (supply_row_8 (5, 0)) := supply_row_8 (5, 0)
theorem supply_8_11 : type_of% (supply_row_8 (5, 1)) := supply_row_8 (5, 1)
theorem supply_8_12 : type_of% (supply_row_8 (6, 0)) := supply_row_8 (6, 0)
theorem supply_8_13 : type_of% (supply_row_8 (6, 1)) := supply_row_8 (6, 1)
theorem supply_8_14 : type_of% (supply_row_8 (7, 0)) := supply_row_8 (7, 0)
theorem supply_8_15 : type_of% (supply_row_8 (7, 1)) := supply_row_8 (7, 1)
theorem supply_8_16 : type_of% (supply_row_8 (8, 0)) := supply_row_8 (8, 0)
theorem supply_8_17 : type_of% (supply_row_8 (8, 1)) := supply_row_8 (8, 1)
theorem supply_8_18 : type_of% (supply_row_8 (9, 0)) := supply_row_8 (9, 0)
theorem supply_8_19 : type_of% (supply_row_8 (9, 1)) := supply_row_8 (9, 1)

theorem supply_row_9 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (4, 1) j =
    literalQ (4, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (4, 1)) j
theorem supply_9_0 : type_of% (supply_row_9 (0, 0)) := supply_row_9 (0, 0)
theorem supply_9_1 : type_of% (supply_row_9 (0, 1)) := supply_row_9 (0, 1)
theorem supply_9_2 : type_of% (supply_row_9 (1, 0)) := supply_row_9 (1, 0)
theorem supply_9_3 : type_of% (supply_row_9 (1, 1)) := supply_row_9 (1, 1)
theorem supply_9_4 : type_of% (supply_row_9 (2, 0)) := supply_row_9 (2, 0)
theorem supply_9_5 : type_of% (supply_row_9 (2, 1)) := supply_row_9 (2, 1)
theorem supply_9_6 : type_of% (supply_row_9 (3, 0)) := supply_row_9 (3, 0)
theorem supply_9_7 : type_of% (supply_row_9 (3, 1)) := supply_row_9 (3, 1)
theorem supply_9_8 : type_of% (supply_row_9 (4, 0)) := supply_row_9 (4, 0)
theorem supply_9_9 : type_of% (supply_row_9 (4, 1)) := supply_row_9 (4, 1)
theorem supply_9_10 : type_of% (supply_row_9 (5, 0)) := supply_row_9 (5, 0)
theorem supply_9_11 : type_of% (supply_row_9 (5, 1)) := supply_row_9 (5, 1)
theorem supply_9_12 : type_of% (supply_row_9 (6, 0)) := supply_row_9 (6, 0)
theorem supply_9_13 : type_of% (supply_row_9 (6, 1)) := supply_row_9 (6, 1)
theorem supply_9_14 : type_of% (supply_row_9 (7, 0)) := supply_row_9 (7, 0)
theorem supply_9_15 : type_of% (supply_row_9 (7, 1)) := supply_row_9 (7, 1)
theorem supply_9_16 : type_of% (supply_row_9 (8, 0)) := supply_row_9 (8, 0)
theorem supply_9_17 : type_of% (supply_row_9 (8, 1)) := supply_row_9 (8, 1)
theorem supply_9_18 : type_of% (supply_row_9 (9, 0)) := supply_row_9 (9, 0)
theorem supply_9_19 : type_of% (supply_row_9 (9, 1)) := supply_row_9 (9, 1)

theorem supply_row_10 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 0) j =
    literalQ (5, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (5, 0)) j
theorem supply_10_0 : type_of% (supply_row_10 (0, 0)) := supply_row_10 (0, 0)
theorem supply_10_1 : type_of% (supply_row_10 (0, 1)) := supply_row_10 (0, 1)
theorem supply_10_2 : type_of% (supply_row_10 (1, 0)) := supply_row_10 (1, 0)
theorem supply_10_3 : type_of% (supply_row_10 (1, 1)) := supply_row_10 (1, 1)
theorem supply_10_4 : type_of% (supply_row_10 (2, 0)) := supply_row_10 (2, 0)
theorem supply_10_5 : type_of% (supply_row_10 (2, 1)) := supply_row_10 (2, 1)
theorem supply_10_6 : type_of% (supply_row_10 (3, 0)) := supply_row_10 (3, 0)
theorem supply_10_7 : type_of% (supply_row_10 (3, 1)) := supply_row_10 (3, 1)
theorem supply_10_8 : type_of% (supply_row_10 (4, 0)) := supply_row_10 (4, 0)
theorem supply_10_9 : type_of% (supply_row_10 (4, 1)) := supply_row_10 (4, 1)
theorem supply_10_10 : type_of% (supply_row_10 (5, 0)) := supply_row_10 (5, 0)
theorem supply_10_11 : type_of% (supply_row_10 (5, 1)) := supply_row_10 (5, 1)
theorem supply_10_12 : type_of% (supply_row_10 (6, 0)) := supply_row_10 (6, 0)
theorem supply_10_13 : type_of% (supply_row_10 (6, 1)) := supply_row_10 (6, 1)
theorem supply_10_14 : type_of% (supply_row_10 (7, 0)) := supply_row_10 (7, 0)
theorem supply_10_15 : type_of% (supply_row_10 (7, 1)) := supply_row_10 (7, 1)
theorem supply_10_16 : type_of% (supply_row_10 (8, 0)) := supply_row_10 (8, 0)
theorem supply_10_17 : type_of% (supply_row_10 (8, 1)) := supply_row_10 (8, 1)
theorem supply_10_18 : type_of% (supply_row_10 (9, 0)) := supply_row_10 (9, 0)
theorem supply_10_19 : type_of% (supply_row_10 (9, 1)) := supply_row_10 (9, 1)

theorem supply_row_11 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (5, 1) j =
    literalQ (5, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (5, 1)) j
theorem supply_11_0 : type_of% (supply_row_11 (0, 0)) := supply_row_11 (0, 0)
theorem supply_11_1 : type_of% (supply_row_11 (0, 1)) := supply_row_11 (0, 1)
theorem supply_11_2 : type_of% (supply_row_11 (1, 0)) := supply_row_11 (1, 0)
theorem supply_11_3 : type_of% (supply_row_11 (1, 1)) := supply_row_11 (1, 1)
theorem supply_11_4 : type_of% (supply_row_11 (2, 0)) := supply_row_11 (2, 0)
theorem supply_11_5 : type_of% (supply_row_11 (2, 1)) := supply_row_11 (2, 1)
theorem supply_11_6 : type_of% (supply_row_11 (3, 0)) := supply_row_11 (3, 0)
theorem supply_11_7 : type_of% (supply_row_11 (3, 1)) := supply_row_11 (3, 1)
theorem supply_11_8 : type_of% (supply_row_11 (4, 0)) := supply_row_11 (4, 0)
theorem supply_11_9 : type_of% (supply_row_11 (4, 1)) := supply_row_11 (4, 1)
theorem supply_11_10 : type_of% (supply_row_11 (5, 0)) := supply_row_11 (5, 0)
theorem supply_11_11 : type_of% (supply_row_11 (5, 1)) := supply_row_11 (5, 1)
theorem supply_11_12 : type_of% (supply_row_11 (6, 0)) := supply_row_11 (6, 0)
theorem supply_11_13 : type_of% (supply_row_11 (6, 1)) := supply_row_11 (6, 1)
theorem supply_11_14 : type_of% (supply_row_11 (7, 0)) := supply_row_11 (7, 0)
theorem supply_11_15 : type_of% (supply_row_11 (7, 1)) := supply_row_11 (7, 1)
theorem supply_11_16 : type_of% (supply_row_11 (8, 0)) := supply_row_11 (8, 0)
theorem supply_11_17 : type_of% (supply_row_11 (8, 1)) := supply_row_11 (8, 1)
theorem supply_11_18 : type_of% (supply_row_11 (9, 0)) := supply_row_11 (9, 0)
theorem supply_11_19 : type_of% (supply_row_11 (9, 1)) := supply_row_11 (9, 1)

theorem supply_row_12 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 0) j =
    literalQ (6, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (6, 0)) j
theorem supply_12_0 : type_of% (supply_row_12 (0, 0)) := supply_row_12 (0, 0)
theorem supply_12_1 : type_of% (supply_row_12 (0, 1)) := supply_row_12 (0, 1)
theorem supply_12_2 : type_of% (supply_row_12 (1, 0)) := supply_row_12 (1, 0)
theorem supply_12_3 : type_of% (supply_row_12 (1, 1)) := supply_row_12 (1, 1)
theorem supply_12_4 : type_of% (supply_row_12 (2, 0)) := supply_row_12 (2, 0)
theorem supply_12_5 : type_of% (supply_row_12 (2, 1)) := supply_row_12 (2, 1)
theorem supply_12_6 : type_of% (supply_row_12 (3, 0)) := supply_row_12 (3, 0)
theorem supply_12_7 : type_of% (supply_row_12 (3, 1)) := supply_row_12 (3, 1)
theorem supply_12_8 : type_of% (supply_row_12 (4, 0)) := supply_row_12 (4, 0)
theorem supply_12_9 : type_of% (supply_row_12 (4, 1)) := supply_row_12 (4, 1)
theorem supply_12_10 : type_of% (supply_row_12 (5, 0)) := supply_row_12 (5, 0)
theorem supply_12_11 : type_of% (supply_row_12 (5, 1)) := supply_row_12 (5, 1)
theorem supply_12_12 : type_of% (supply_row_12 (6, 0)) := supply_row_12 (6, 0)
theorem supply_12_13 : type_of% (supply_row_12 (6, 1)) := supply_row_12 (6, 1)
theorem supply_12_14 : type_of% (supply_row_12 (7, 0)) := supply_row_12 (7, 0)
theorem supply_12_15 : type_of% (supply_row_12 (7, 1)) := supply_row_12 (7, 1)
theorem supply_12_16 : type_of% (supply_row_12 (8, 0)) := supply_row_12 (8, 0)
theorem supply_12_17 : type_of% (supply_row_12 (8, 1)) := supply_row_12 (8, 1)
theorem supply_12_18 : type_of% (supply_row_12 (9, 0)) := supply_row_12 (9, 0)
theorem supply_12_19 : type_of% (supply_row_12 (9, 1)) := supply_row_12 (9, 1)

theorem supply_row_13 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (6, 1) j =
    literalQ (6, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (6, 1)) j
theorem supply_13_0 : type_of% (supply_row_13 (0, 0)) := supply_row_13 (0, 0)
theorem supply_13_1 : type_of% (supply_row_13 (0, 1)) := supply_row_13 (0, 1)
theorem supply_13_2 : type_of% (supply_row_13 (1, 0)) := supply_row_13 (1, 0)
theorem supply_13_3 : type_of% (supply_row_13 (1, 1)) := supply_row_13 (1, 1)
theorem supply_13_4 : type_of% (supply_row_13 (2, 0)) := supply_row_13 (2, 0)
theorem supply_13_5 : type_of% (supply_row_13 (2, 1)) := supply_row_13 (2, 1)
theorem supply_13_6 : type_of% (supply_row_13 (3, 0)) := supply_row_13 (3, 0)
theorem supply_13_7 : type_of% (supply_row_13 (3, 1)) := supply_row_13 (3, 1)
theorem supply_13_8 : type_of% (supply_row_13 (4, 0)) := supply_row_13 (4, 0)
theorem supply_13_9 : type_of% (supply_row_13 (4, 1)) := supply_row_13 (4, 1)
theorem supply_13_10 : type_of% (supply_row_13 (5, 0)) := supply_row_13 (5, 0)
theorem supply_13_11 : type_of% (supply_row_13 (5, 1)) := supply_row_13 (5, 1)
theorem supply_13_12 : type_of% (supply_row_13 (6, 0)) := supply_row_13 (6, 0)
theorem supply_13_13 : type_of% (supply_row_13 (6, 1)) := supply_row_13 (6, 1)
theorem supply_13_14 : type_of% (supply_row_13 (7, 0)) := supply_row_13 (7, 0)
theorem supply_13_15 : type_of% (supply_row_13 (7, 1)) := supply_row_13 (7, 1)
theorem supply_13_16 : type_of% (supply_row_13 (8, 0)) := supply_row_13 (8, 0)
theorem supply_13_17 : type_of% (supply_row_13 (8, 1)) := supply_row_13 (8, 1)
theorem supply_13_18 : type_of% (supply_row_13 (9, 0)) := supply_row_13 (9, 0)
theorem supply_13_19 : type_of% (supply_row_13 (9, 1)) := supply_row_13 (9, 1)

theorem supply_row_14 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 0) j =
    literalQ (7, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (7, 0)) j
theorem supply_14_0 : type_of% (supply_row_14 (0, 0)) := supply_row_14 (0, 0)
theorem supply_14_1 : type_of% (supply_row_14 (0, 1)) := supply_row_14 (0, 1)
theorem supply_14_2 : type_of% (supply_row_14 (1, 0)) := supply_row_14 (1, 0)
theorem supply_14_3 : type_of% (supply_row_14 (1, 1)) := supply_row_14 (1, 1)
theorem supply_14_4 : type_of% (supply_row_14 (2, 0)) := supply_row_14 (2, 0)
theorem supply_14_5 : type_of% (supply_row_14 (2, 1)) := supply_row_14 (2, 1)
theorem supply_14_6 : type_of% (supply_row_14 (3, 0)) := supply_row_14 (3, 0)
theorem supply_14_7 : type_of% (supply_row_14 (3, 1)) := supply_row_14 (3, 1)
theorem supply_14_8 : type_of% (supply_row_14 (4, 0)) := supply_row_14 (4, 0)
theorem supply_14_9 : type_of% (supply_row_14 (4, 1)) := supply_row_14 (4, 1)
theorem supply_14_10 : type_of% (supply_row_14 (5, 0)) := supply_row_14 (5, 0)
theorem supply_14_11 : type_of% (supply_row_14 (5, 1)) := supply_row_14 (5, 1)
theorem supply_14_12 : type_of% (supply_row_14 (6, 0)) := supply_row_14 (6, 0)
theorem supply_14_13 : type_of% (supply_row_14 (6, 1)) := supply_row_14 (6, 1)
theorem supply_14_14 : type_of% (supply_row_14 (7, 0)) := supply_row_14 (7, 0)
theorem supply_14_15 : type_of% (supply_row_14 (7, 1)) := supply_row_14 (7, 1)
theorem supply_14_16 : type_of% (supply_row_14 (8, 0)) := supply_row_14 (8, 0)
theorem supply_14_17 : type_of% (supply_row_14 (8, 1)) := supply_row_14 (8, 1)
theorem supply_14_18 : type_of% (supply_row_14 (9, 0)) := supply_row_14 (9, 0)
theorem supply_14_19 : type_of% (supply_row_14 (9, 1)) := supply_row_14 (9, 1)

theorem supply_row_15 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (7, 1) j =
    literalQ (7, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (7, 1)) j
theorem supply_15_0 : type_of% (supply_row_15 (0, 0)) := supply_row_15 (0, 0)
theorem supply_15_1 : type_of% (supply_row_15 (0, 1)) := supply_row_15 (0, 1)
theorem supply_15_2 : type_of% (supply_row_15 (1, 0)) := supply_row_15 (1, 0)
theorem supply_15_3 : type_of% (supply_row_15 (1, 1)) := supply_row_15 (1, 1)
theorem supply_15_4 : type_of% (supply_row_15 (2, 0)) := supply_row_15 (2, 0)
theorem supply_15_5 : type_of% (supply_row_15 (2, 1)) := supply_row_15 (2, 1)
theorem supply_15_6 : type_of% (supply_row_15 (3, 0)) := supply_row_15 (3, 0)
theorem supply_15_7 : type_of% (supply_row_15 (3, 1)) := supply_row_15 (3, 1)
theorem supply_15_8 : type_of% (supply_row_15 (4, 0)) := supply_row_15 (4, 0)
theorem supply_15_9 : type_of% (supply_row_15 (4, 1)) := supply_row_15 (4, 1)
theorem supply_15_10 : type_of% (supply_row_15 (5, 0)) := supply_row_15 (5, 0)
theorem supply_15_11 : type_of% (supply_row_15 (5, 1)) := supply_row_15 (5, 1)
theorem supply_15_12 : type_of% (supply_row_15 (6, 0)) := supply_row_15 (6, 0)
theorem supply_15_13 : type_of% (supply_row_15 (6, 1)) := supply_row_15 (6, 1)
theorem supply_15_14 : type_of% (supply_row_15 (7, 0)) := supply_row_15 (7, 0)
theorem supply_15_15 : type_of% (supply_row_15 (7, 1)) := supply_row_15 (7, 1)
theorem supply_15_16 : type_of% (supply_row_15 (8, 0)) := supply_row_15 (8, 0)
theorem supply_15_17 : type_of% (supply_row_15 (8, 1)) := supply_row_15 (8, 1)
theorem supply_15_18 : type_of% (supply_row_15 (9, 0)) := supply_row_15 (9, 0)
theorem supply_15_19 : type_of% (supply_row_15 (9, 1)) := supply_row_15 (9, 1)

theorem supply_row_16 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 0) j =
    literalQ (8, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (8, 0)) j
theorem supply_16_0 : type_of% (supply_row_16 (0, 0)) := supply_row_16 (0, 0)
theorem supply_16_1 : type_of% (supply_row_16 (0, 1)) := supply_row_16 (0, 1)
theorem supply_16_2 : type_of% (supply_row_16 (1, 0)) := supply_row_16 (1, 0)
theorem supply_16_3 : type_of% (supply_row_16 (1, 1)) := supply_row_16 (1, 1)
theorem supply_16_4 : type_of% (supply_row_16 (2, 0)) := supply_row_16 (2, 0)
theorem supply_16_5 : type_of% (supply_row_16 (2, 1)) := supply_row_16 (2, 1)
theorem supply_16_6 : type_of% (supply_row_16 (3, 0)) := supply_row_16 (3, 0)
theorem supply_16_7 : type_of% (supply_row_16 (3, 1)) := supply_row_16 (3, 1)
theorem supply_16_8 : type_of% (supply_row_16 (4, 0)) := supply_row_16 (4, 0)
theorem supply_16_9 : type_of% (supply_row_16 (4, 1)) := supply_row_16 (4, 1)
theorem supply_16_10 : type_of% (supply_row_16 (5, 0)) := supply_row_16 (5, 0)
theorem supply_16_11 : type_of% (supply_row_16 (5, 1)) := supply_row_16 (5, 1)
theorem supply_16_12 : type_of% (supply_row_16 (6, 0)) := supply_row_16 (6, 0)
theorem supply_16_13 : type_of% (supply_row_16 (6, 1)) := supply_row_16 (6, 1)
theorem supply_16_14 : type_of% (supply_row_16 (7, 0)) := supply_row_16 (7, 0)
theorem supply_16_15 : type_of% (supply_row_16 (7, 1)) := supply_row_16 (7, 1)
theorem supply_16_16 : type_of% (supply_row_16 (8, 0)) := supply_row_16 (8, 0)
theorem supply_16_17 : type_of% (supply_row_16 (8, 1)) := supply_row_16 (8, 1)
theorem supply_16_18 : type_of% (supply_row_16 (9, 0)) := supply_row_16 (9, 0)
theorem supply_16_19 : type_of% (supply_row_16 (9, 1)) := supply_row_16 (9, 1)

theorem supply_row_17 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (8, 1) j =
    literalQ (8, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (8, 1)) j
theorem supply_17_0 : type_of% (supply_row_17 (0, 0)) := supply_row_17 (0, 0)
theorem supply_17_1 : type_of% (supply_row_17 (0, 1)) := supply_row_17 (0, 1)
theorem supply_17_2 : type_of% (supply_row_17 (1, 0)) := supply_row_17 (1, 0)
theorem supply_17_3 : type_of% (supply_row_17 (1, 1)) := supply_row_17 (1, 1)
theorem supply_17_4 : type_of% (supply_row_17 (2, 0)) := supply_row_17 (2, 0)
theorem supply_17_5 : type_of% (supply_row_17 (2, 1)) := supply_row_17 (2, 1)
theorem supply_17_6 : type_of% (supply_row_17 (3, 0)) := supply_row_17 (3, 0)
theorem supply_17_7 : type_of% (supply_row_17 (3, 1)) := supply_row_17 (3, 1)
theorem supply_17_8 : type_of% (supply_row_17 (4, 0)) := supply_row_17 (4, 0)
theorem supply_17_9 : type_of% (supply_row_17 (4, 1)) := supply_row_17 (4, 1)
theorem supply_17_10 : type_of% (supply_row_17 (5, 0)) := supply_row_17 (5, 0)
theorem supply_17_11 : type_of% (supply_row_17 (5, 1)) := supply_row_17 (5, 1)
theorem supply_17_12 : type_of% (supply_row_17 (6, 0)) := supply_row_17 (6, 0)
theorem supply_17_13 : type_of% (supply_row_17 (6, 1)) := supply_row_17 (6, 1)
theorem supply_17_14 : type_of% (supply_row_17 (7, 0)) := supply_row_17 (7, 0)
theorem supply_17_15 : type_of% (supply_row_17 (7, 1)) := supply_row_17 (7, 1)
theorem supply_17_16 : type_of% (supply_row_17 (8, 0)) := supply_row_17 (8, 0)
theorem supply_17_17 : type_of% (supply_row_17 (8, 1)) := supply_row_17 (8, 1)
theorem supply_17_18 : type_of% (supply_row_17 (9, 0)) := supply_row_17 (9, 0)
theorem supply_17_19 : type_of% (supply_row_17 (9, 1)) := supply_row_17 (9, 1)

theorem supply_row_18 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 0) j =
    literalQ (9, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (9, 0)) j
theorem supply_18_0 : type_of% (supply_row_18 (0, 0)) := supply_row_18 (0, 0)
theorem supply_18_1 : type_of% (supply_row_18 (0, 1)) := supply_row_18 (0, 1)
theorem supply_18_2 : type_of% (supply_row_18 (1, 0)) := supply_row_18 (1, 0)
theorem supply_18_3 : type_of% (supply_row_18 (1, 1)) := supply_row_18 (1, 1)
theorem supply_18_4 : type_of% (supply_row_18 (2, 0)) := supply_row_18 (2, 0)
theorem supply_18_5 : type_of% (supply_row_18 (2, 1)) := supply_row_18 (2, 1)
theorem supply_18_6 : type_of% (supply_row_18 (3, 0)) := supply_row_18 (3, 0)
theorem supply_18_7 : type_of% (supply_row_18 (3, 1)) := supply_row_18 (3, 1)
theorem supply_18_8 : type_of% (supply_row_18 (4, 0)) := supply_row_18 (4, 0)
theorem supply_18_9 : type_of% (supply_row_18 (4, 1)) := supply_row_18 (4, 1)
theorem supply_18_10 : type_of% (supply_row_18 (5, 0)) := supply_row_18 (5, 0)
theorem supply_18_11 : type_of% (supply_row_18 (5, 1)) := supply_row_18 (5, 1)
theorem supply_18_12 : type_of% (supply_row_18 (6, 0)) := supply_row_18 (6, 0)
theorem supply_18_13 : type_of% (supply_row_18 (6, 1)) := supply_row_18 (6, 1)
theorem supply_18_14 : type_of% (supply_row_18 (7, 0)) := supply_row_18 (7, 0)
theorem supply_18_15 : type_of% (supply_row_18 (7, 1)) := supply_row_18 (7, 1)
theorem supply_18_16 : type_of% (supply_row_18 (8, 0)) := supply_row_18 (8, 0)
theorem supply_18_17 : type_of% (supply_row_18 (8, 1)) := supply_row_18 (8, 1)
theorem supply_18_18 : type_of% (supply_row_18 (9, 0)) := supply_row_18 (9, 0)
theorem supply_18_19 : type_of% (supply_row_18 (9, 1)) := supply_row_18 (9, 1)

theorem supply_row_19 (j : Fin 10 × Fin 2) :
    supplyMatrix caseThree (endpointGamma caseThree .lower) (9, 1) j =
    literalQ (9, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (9, 1)) j
theorem supply_19_0 : type_of% (supply_row_19 (0, 0)) := supply_row_19 (0, 0)
theorem supply_19_1 : type_of% (supply_row_19 (0, 1)) := supply_row_19 (0, 1)
theorem supply_19_2 : type_of% (supply_row_19 (1, 0)) := supply_row_19 (1, 0)
theorem supply_19_3 : type_of% (supply_row_19 (1, 1)) := supply_row_19 (1, 1)
theorem supply_19_4 : type_of% (supply_row_19 (2, 0)) := supply_row_19 (2, 0)
theorem supply_19_5 : type_of% (supply_row_19 (2, 1)) := supply_row_19 (2, 1)
theorem supply_19_6 : type_of% (supply_row_19 (3, 0)) := supply_row_19 (3, 0)
theorem supply_19_7 : type_of% (supply_row_19 (3, 1)) := supply_row_19 (3, 1)
theorem supply_19_8 : type_of% (supply_row_19 (4, 0)) := supply_row_19 (4, 0)
theorem supply_19_9 : type_of% (supply_row_19 (4, 1)) := supply_row_19 (4, 1)
theorem supply_19_10 : type_of% (supply_row_19 (5, 0)) := supply_row_19 (5, 0)
theorem supply_19_11 : type_of% (supply_row_19 (5, 1)) := supply_row_19 (5, 1)
theorem supply_19_12 : type_of% (supply_row_19 (6, 0)) := supply_row_19 (6, 0)
theorem supply_19_13 : type_of% (supply_row_19 (6, 1)) := supply_row_19 (6, 1)
theorem supply_19_14 : type_of% (supply_row_19 (7, 0)) := supply_row_19 (7, 0)
theorem supply_19_15 : type_of% (supply_row_19 (7, 1)) := supply_row_19 (7, 1)
theorem supply_19_16 : type_of% (supply_row_19 (8, 0)) := supply_row_19 (8, 0)
theorem supply_19_17 : type_of% (supply_row_19 (8, 1)) := supply_row_19 (8, 1)
theorem supply_19_18 : type_of% (supply_row_19 (9, 0)) := supply_row_19 (9, 0)
theorem supply_19_19 : type_of% (supply_row_19 (9, 1)) := supply_row_19 (9, 1)

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the lower endpoint `3/2` of the memory-two certificate, the supply matrix
reconstructed from the quadratic definition agrees entrywise with the exact rational table. -/
theorem supplyMatrix_eq : supplyMatrix caseOne (endpointGamma caseOne .lower) = literalQ := by
  apply Matrix.ext
  simp_rw [supplyMatrix_factored]
  admm_decide_entries

theorem supply_row_0 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 0) j =
    literalQ (0, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (0, 0)) j
theorem supply_0_0 : type_of% (supply_row_0 (0, 0)) := supply_row_0 (0, 0)
theorem supply_0_1 : type_of% (supply_row_0 (0, 1)) := supply_row_0 (0, 1)
theorem supply_0_2 : type_of% (supply_row_0 (1, 0)) := supply_row_0 (1, 0)
theorem supply_0_3 : type_of% (supply_row_0 (1, 1)) := supply_row_0 (1, 1)
theorem supply_0_4 : type_of% (supply_row_0 (2, 0)) := supply_row_0 (2, 0)
theorem supply_0_5 : type_of% (supply_row_0 (2, 1)) := supply_row_0 (2, 1)
theorem supply_0_6 : type_of% (supply_row_0 (3, 0)) := supply_row_0 (3, 0)
theorem supply_0_7 : type_of% (supply_row_0 (3, 1)) := supply_row_0 (3, 1)

theorem supply_row_1 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (0, 1) j =
    literalQ (0, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (0, 1)) j
theorem supply_1_0 : type_of% (supply_row_1 (0, 0)) := supply_row_1 (0, 0)
theorem supply_1_1 : type_of% (supply_row_1 (0, 1)) := supply_row_1 (0, 1)
theorem supply_1_2 : type_of% (supply_row_1 (1, 0)) := supply_row_1 (1, 0)
theorem supply_1_3 : type_of% (supply_row_1 (1, 1)) := supply_row_1 (1, 1)
theorem supply_1_4 : type_of% (supply_row_1 (2, 0)) := supply_row_1 (2, 0)
theorem supply_1_5 : type_of% (supply_row_1 (2, 1)) := supply_row_1 (2, 1)
theorem supply_1_6 : type_of% (supply_row_1 (3, 0)) := supply_row_1 (3, 0)
theorem supply_1_7 : type_of% (supply_row_1 (3, 1)) := supply_row_1 (3, 1)

theorem supply_row_2 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 0) j =
    literalQ (1, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (1, 0)) j
theorem supply_2_0 : type_of% (supply_row_2 (0, 0)) := supply_row_2 (0, 0)
theorem supply_2_1 : type_of% (supply_row_2 (0, 1)) := supply_row_2 (0, 1)
theorem supply_2_2 : type_of% (supply_row_2 (1, 0)) := supply_row_2 (1, 0)
theorem supply_2_3 : type_of% (supply_row_2 (1, 1)) := supply_row_2 (1, 1)
theorem supply_2_4 : type_of% (supply_row_2 (2, 0)) := supply_row_2 (2, 0)
theorem supply_2_5 : type_of% (supply_row_2 (2, 1)) := supply_row_2 (2, 1)
theorem supply_2_6 : type_of% (supply_row_2 (3, 0)) := supply_row_2 (3, 0)
theorem supply_2_7 : type_of% (supply_row_2 (3, 1)) := supply_row_2 (3, 1)

theorem supply_row_3 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (1, 1) j =
    literalQ (1, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (1, 1)) j
theorem supply_3_0 : type_of% (supply_row_3 (0, 0)) := supply_row_3 (0, 0)
theorem supply_3_1 : type_of% (supply_row_3 (0, 1)) := supply_row_3 (0, 1)
theorem supply_3_2 : type_of% (supply_row_3 (1, 0)) := supply_row_3 (1, 0)
theorem supply_3_3 : type_of% (supply_row_3 (1, 1)) := supply_row_3 (1, 1)
theorem supply_3_4 : type_of% (supply_row_3 (2, 0)) := supply_row_3 (2, 0)
theorem supply_3_5 : type_of% (supply_row_3 (2, 1)) := supply_row_3 (2, 1)
theorem supply_3_6 : type_of% (supply_row_3 (3, 0)) := supply_row_3 (3, 0)
theorem supply_3_7 : type_of% (supply_row_3 (3, 1)) := supply_row_3 (3, 1)

theorem supply_row_4 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 0) j =
    literalQ (2, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (2, 0)) j
theorem supply_4_0 : type_of% (supply_row_4 (0, 0)) := supply_row_4 (0, 0)
theorem supply_4_1 : type_of% (supply_row_4 (0, 1)) := supply_row_4 (0, 1)
theorem supply_4_2 : type_of% (supply_row_4 (1, 0)) := supply_row_4 (1, 0)
theorem supply_4_3 : type_of% (supply_row_4 (1, 1)) := supply_row_4 (1, 1)
theorem supply_4_4 : type_of% (supply_row_4 (2, 0)) := supply_row_4 (2, 0)
theorem supply_4_5 : type_of% (supply_row_4 (2, 1)) := supply_row_4 (2, 1)
theorem supply_4_6 : type_of% (supply_row_4 (3, 0)) := supply_row_4 (3, 0)
theorem supply_4_7 : type_of% (supply_row_4 (3, 1)) := supply_row_4 (3, 1)

theorem supply_row_5 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (2, 1) j =
    literalQ (2, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (2, 1)) j
theorem supply_5_0 : type_of% (supply_row_5 (0, 0)) := supply_row_5 (0, 0)
theorem supply_5_1 : type_of% (supply_row_5 (0, 1)) := supply_row_5 (0, 1)
theorem supply_5_2 : type_of% (supply_row_5 (1, 0)) := supply_row_5 (1, 0)
theorem supply_5_3 : type_of% (supply_row_5 (1, 1)) := supply_row_5 (1, 1)
theorem supply_5_4 : type_of% (supply_row_5 (2, 0)) := supply_row_5 (2, 0)
theorem supply_5_5 : type_of% (supply_row_5 (2, 1)) := supply_row_5 (2, 1)
theorem supply_5_6 : type_of% (supply_row_5 (3, 0)) := supply_row_5 (3, 0)
theorem supply_5_7 : type_of% (supply_row_5 (3, 1)) := supply_row_5 (3, 1)

theorem supply_row_6 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 0) j =
    literalQ (3, 0) j :=
  congr_fun (congr_fun supplyMatrix_eq (3, 0)) j
theorem supply_6_0 : type_of% (supply_row_6 (0, 0)) := supply_row_6 (0, 0)
theorem supply_6_1 : type_of% (supply_row_6 (0, 1)) := supply_row_6 (0, 1)
theorem supply_6_2 : type_of% (supply_row_6 (1, 0)) := supply_row_6 (1, 0)
theorem supply_6_3 : type_of% (supply_row_6 (1, 1)) := supply_row_6 (1, 1)
theorem supply_6_4 : type_of% (supply_row_6 (2, 0)) := supply_row_6 (2, 0)
theorem supply_6_5 : type_of% (supply_row_6 (2, 1)) := supply_row_6 (2, 1)
theorem supply_6_6 : type_of% (supply_row_6 (3, 0)) := supply_row_6 (3, 0)
theorem supply_6_7 : type_of% (supply_row_6 (3, 1)) := supply_row_6 (3, 1)

theorem supply_row_7 (j : Fin 4 × Fin 2) : supplyMatrix caseOne (endpointGamma caseOne .lower) (3, 1) j =
    literalQ (3, 1) j :=
  congr_fun (congr_fun supplyMatrix_eq (3, 1)) j
theorem supply_7_0 : type_of% (supply_row_7 (0, 0)) := supply_row_7 (0, 0)
theorem supply_7_1 : type_of% (supply_row_7 (0, 1)) := supply_row_7 (0, 1)
theorem supply_7_2 : type_of% (supply_row_7 (1, 0)) := supply_row_7 (1, 0)
theorem supply_7_3 : type_of% (supply_row_7 (1, 1)) := supply_row_7 (1, 1)
theorem supply_7_4 : type_of% (supply_row_7 (2, 0)) := supply_row_7 (2, 0)
theorem supply_7_5 : type_of% (supply_row_7 (2, 1)) := supply_row_7 (2, 1)
theorem supply_7_6 : type_of% (supply_row_7 (3, 0)) := supply_row_7 (3, 0)
theorem supply_7_7 : type_of% (supply_row_7 (3, 1)) := supply_row_7 (3, 1)

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge
