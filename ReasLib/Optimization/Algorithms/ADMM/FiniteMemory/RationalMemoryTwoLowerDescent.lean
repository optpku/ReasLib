/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryTwoLowerEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointSupply
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerDescentPivots
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Lower-endpoint descent for the memory-two certificate

The eight-dimensional descent table gives the difference of the symmetrized
previous and current storage embeddings after subtracting the supply matrix.
It kills both constant modes, and its six-dimensional leading principal block
is the candidate for the positive LDL pivot check. An equality for the
reconstructed storage transfers the kernel and pivot conclusions to the
reconstructed descent matrix.
-/

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

open MatrixAssembly

-- Check the finite arithmetic after every table entry has a definitional lookup proof.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- For the memory-two ADMM certificate at the lower endpoint, the symmetrized
previous storage padding minus the symmetrized current storage padding and the
supply matrix equals the literal descent matrix entrywise. -/
theorem padded_sub_supply_eq_literalDescent (i j : Fin 4 × Fin 2) :
    (previousPadding literalP i j + previousPadding literalP j i) / 2 -
      (currentPadding literalP i j + currentPadding literalP j i) / 2 -
      literalQ i j = literalDescent i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The literal lower-endpoint descent matrix annihilates both stacked constant modes. -/
theorem literalDescent_mul_constantModes : literalDescent * constantModes 4 = 0 := by
  ext ⟨i, a⟩ b
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The leading principal block of the literal lower-endpoint descent matrix
agrees entrywise with the descent candidate when both lag coordinates are
embedded by `Fin.castSucc`. -/
theorem literalDescent_castSucc_apply (i j : Fin 3 × Fin 2) :
    literalDescent (i.1.castSucc, i.2) (j.1.castSucc, j.2) = Lower.Descent.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

/-- If the reconstructed storage matrix for the memory-two ADMM certificate at its lower
endpoint equals the literal storage matrix, the reconstructed descent matrix equals the
literal descent matrix. -/
theorem descentMatrix_eq_literalDescent
    (hP : storageMatrix caseOne .lower = literalP) :
    descentMatrix caseOne .lower = literalDescent := by
  ext i j
  rw [descentMatrix_factored, hP, supplyMatrix_eq]
  exact padded_sub_supply_eq_literalDescent i j

/-- If the reconstructed storage matrix for the memory-two ADMM certificate at its lower
endpoint equals the literal storage matrix, the reconstructed descent matrix annihilates
both stacked constant modes, and every unpivoted LDL pivot of its leading principal block
strictly exceeds `1 / 10000000`. -/
theorem descentMatrix_kernel_and_positivePivots
    (hP : storageMatrix caseOne .lower = literalP) :
    descentMatrix caseOne .lower * constantModes 4 = 0 ∧
      PositivePivots (1 / 10000000) (descentPrincipal caseOne .lower) := by
  constructor
  · rw [descentMatrix_eq_literalDescent hP]
    exact literalDescent_mul_constantModes
  · have hPrincipal : descentPrincipal caseOne .lower = Lower.Descent.candidateK := by
      ext i j
      rw [descentPrincipal_apply, descentMatrix_eq_literalDescent hP]
      exact literalDescent_castSucc_apply i j
    rw [hPrincipal]
    exact Lower.Descent.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge
