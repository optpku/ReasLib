/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.DecideEntries

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries

/-
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Exact rational supply entries at the upper endpoint of the memory-two ADMM certificate.

The indexed row and entry lemmas specialize the matrix equalities in
paired-coordinate order. -/

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- Every entry of the exact literal table agrees with the rational matrix reconstructed
from the memory-two ADMM supply quadratic at the upper endpoint `17/10`. -/
theorem supplyMatrix_eq :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) = literalQ := by
  apply Matrix.ext
  simp_rw [supplyMatrix_factored]
  admm_decide_entries

theorem supply_row_0 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 0) j =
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

theorem supply_row_1 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (0, 1) j =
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

theorem supply_row_2 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 0) j =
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

theorem supply_row_3 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (1, 1) j =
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

theorem supply_row_4 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 0) j =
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

theorem supply_row_5 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (2, 1) j =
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

theorem supply_row_6 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 0) j =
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

theorem supply_row_7 (j : Fin 4 × Fin 2) :
    supplyMatrix ADMM.FiniteMemory.Reconstruction.caseOne
      (endpointGamma ADMM.FiniteMemory.Reconstruction.caseOne .upper) (3, 1) j =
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

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge
