/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.DecideEntries

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperDescentMatrixEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperDescentPivots
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperSupplyEntries
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-!
# Memory-two descent at the upper endpoint

This module verifies the eight-coordinate rational descent table from
the symmetrized previous and current storage embeddings and the supply
matrix. If the reconstructed storage agrees with its rational table,
both constant modes lie in the kernel of the descent matrix, and the
six-coordinate leading principal block has positive LDL pivots.
-/

@[expose] public section

set_option maxRecDepth 4096

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

open MatrixAssembly

/-- The exact rational rows of the memory-two ADMM descent candidate at the upper
endpoint `17 / 10`. These rows provide candidate data for a separate descent certification. -/
def literalDescentData : List (List ℚ) := [
  [(1570073 / 50000000), (13764243 / 500000000), (-557297 / 25000000), (-540777 / 20000000),
    (-621951 / 12500000), (-13347293 / 500000000), (81293 / 2000000), (524099 / 20000000)],
  [(13764243 / 500000000), (15185563 / 500000000), (-14596299 / 1000000000), (-27338337 / 1000000000),
    (-53578687 / 1000000000), (-29237739 / 1000000000), (81293 / 2000000), (524099 / 20000000)],
  [(-557297 / 25000000), (-14596299 / 1000000000), (611539 / 20000000), (5402661 / 250000000),
    (115537 / 20000000), (2508869 / 1000000000), (-87887 / 6250000), (-4761607 / 500000000)],
  [(-540777 / 20000000), (-27338337 / 1000000000), (5402661 / 250000000), (1543591 / 50000000),
    (38025019 / 1000000000), (8930089 / 500000000), (-32596813 / 1000000000), (-21393661 / 1000000000)],
  [(-621951 / 12500000), (-53578687 / 1000000000), (115537 / 20000000), (38025019 / 1000000000),
    (1380917 / 10000000), (75261887 / 1000000000), (-9411247 / 100000000), (-59708219 / 1000000000)],
  [(-13347293 / 500000000), (-29237739 / 1000000000), (2508869 / 1000000000), (8930089 / 500000000),
    (75261887 / 1000000000), (12024663 / 250000000), (-5107617 / 100000000), (-36721091 / 1000000000)],
  [(81293 / 2000000), (81293 / 2000000), (-87887 / 6250000), (-32596813 / 1000000000),
    (-9411247 / 100000000), (-5107617 / 100000000), (6752789 / 100000000), (43026483 / 1000000000)],
  [(524099 / 20000000), (524099 / 20000000), (-4761607 / 500000000), (-21393661 / 1000000000),
    (-59708219 / 1000000000), (-36721091 / 1000000000), (43026483 / 1000000000), (15954901 / 500000000)]
]

/-- Decode the upper-endpoint descent candidate on two paired `Fin 4 × Fin 2` axes,
with each lag followed by its two components. -/
def literalDescent : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ :=
  pairedMatrixOfRows literalDescentData

generate_rational_lookups lookup_descent from literalDescent
  with_doc "The entry of the upper-endpoint descent candidate at row `{row}` and column `{column}`."

generate_rational_lookups lookup_previous from previousPadding literalP
  with_doc "The entry of the upper-endpoint storage matrix padded on the previous history at row `{row}` and column `{column}`."

generate_rational_lookups lookup_current from currentPadding literalP
  with_doc "The entry of the upper-endpoint storage matrix padded on the current history at row `{row}` and column `{column}`."

set_option maxHeartbeats 16000000 in
/-- At the upper endpoint, the symmetrized previous storage padding minus the
symmetrized current storage padding and the supply matrix equals the literal
descent matrix entrywise. -/
theorem padded_sub_supply_eq_literalDescent (i j : Fin 4 × Fin 2) :
    (previousPadding literalP i j + previousPadding literalP j i) / 2 -
      (currentPadding literalP i j + currentPadding literalP j i) / 2 -
      literalQ i j = literalDescent i j := by
  revert i j
  admm_decide_entries

set_option maxHeartbeats 16000000 in
/-- The literal upper-endpoint descent matrix annihilates both stacked constant modes. -/
theorem literalDescent_mul_constantModes : literalDescent * constantModes 4 = 0 := by
  apply Matrix.ext
  simp_rw [mul_constantModes]
  admm_decide_entries

set_option maxHeartbeats 16000000 in
/-- The leading principal block of the literal upper-endpoint descent matrix agrees
entrywise with the descent candidate when both lag coordinates are embedded by
`Fin.castSucc`. -/
theorem literalDescent_castSucc_apply (i j : Fin 3 × Fin 2) :
    literalDescent (i.1.castSucc, i.2) (j.1.castSucc, j.2) = Upper.Descent.candidateK i j := by
  revert i j
  admm_decide_entries

/-- If the reconstructed storage matrix for the memory-two ADMM certificate at its upper
endpoint equals the literal storage matrix, the reconstructed descent matrix equals the
literal descent matrix. -/
theorem descentMatrix_eq_literalDescent
    (hP : storageMatrix caseOne .upper = literalP) :
    descentMatrix caseOne .upper = literalDescent := by
  ext i j
  rw [descentMatrix_factored, hP, supplyMatrix_eq]
  exact padded_sub_supply_eq_literalDescent i j

/-- If the reconstructed storage matrix for the memory-two ADMM certificate at its upper
endpoint equals the literal storage matrix, the reconstructed descent matrix annihilates
both stacked constant modes, and every unpivoted LDL pivot of its leading principal block
strictly exceeds `1 / 10000000`. -/
theorem descentMatrix_kernel_and_positivePivots
    (hP : storageMatrix caseOne .upper = literalP) :
    descentMatrix caseOne .upper * constantModes 4 = 0 ∧
      PositivePivots (1 / 10000000) (descentPrincipal caseOne .upper) := by
  constructor
  · rw [descentMatrix_eq_literalDescent hP]
    exact literalDescent_mul_constantModes
  · have hPrincipal : descentPrincipal caseOne .upper = Upper.Descent.candidateK := by
      ext i j
      rw [descentPrincipal_apply, descentMatrix_eq_literalDescent hP]
      exact literalDescent_castSucc_apply i j
    rw [hPrincipal]
    exact Upper.Descent.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge
