/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemorySixUpperDescentEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperEndpointSupply
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperDescentMatrixEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperDescentPivots
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Upper-endpoint descent for the memory-six certificate

The sixteen-dimensional rational descent matrix equals the symmetrized previous
storage embedding minus the symmetrized current embedding and the supply matrix.
It annihilates the two constant modes, and its fourteen-dimensional leading
principal block agrees with the candidate used to verify positive LDL pivots.
The reconstructed descent matrix inherits these properties once the reconstructed
storage matrix agrees with its table.
-/

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the memory-six ADMM upper endpoint, the symmetrized previous storage
padding minus the symmetrized current storage padding and the supply matrix
equals the literal descent matrix entrywise on `Fin 8 × Fin 2`. -/
theorem padded_sub_supply_eq_literalDescent (i j : Fin 8 × Fin 2) :
    (previousPadding literalP i j + previousPadding literalP j i) / 2 -
      (currentPadding literalP i j + currentPadding literalP j i) / 2 -
      literalQ i j = literalDescent i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The 16-by-16 rational descent matrix at the memory-six ADMM upper endpoint
annihilates both stacked constant modes. -/
theorem literalDescent_mul_constantModes : literalDescent * constantModes 8 = 0 := by
  ext ⟨i, a⟩ b
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The leading 14-by-14 principal block of the memory-six ADMM upper-endpoint
descent matrix agrees entrywise with the rational descent candidate when both
lag coordinates are embedded by `Fin.castSucc`. -/
theorem literalDescent_castSucc_apply (i j : Fin 7 × Fin 2) :
    literalDescent (i.1.castSucc, i.2) (j.1.castSucc, j.2) = Upper.Descent.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

/-- If the reconstructed storage matrix for the memory-six ADMM certificate at its upper
endpoint equals the literal storage matrix, the reconstructed descent matrix equals the
literal descent matrix. -/
theorem descentMatrix_eq_literalDescent (hP : storageMatrix caseTwo .upper = literalP) :
    descentMatrix caseTwo .upper = literalDescent := by
  ext i j
  rw [descentMatrix_factored, hP, supplyMatrix_eq]
  exact padded_sub_supply_eq_literalDescent i j

/-- If the reconstructed storage matrix for the memory-six ADMM certificate at its upper
endpoint equals the literal storage matrix, the reconstructed descent matrix annihilates
both stacked constant modes, and every unpivoted LDL pivot of its leading principal block
strictly exceeds `1 / 10000000`. -/
theorem descentMatrix_kernel_and_positivePivots (hP : storageMatrix caseTwo .upper = literalP) :
    descentMatrix caseTwo .upper * constantModes 8 = 0 ∧
      PositivePivots (1 / 10000000) (descentPrincipal caseTwo .upper) := by
  constructor
  · rw [descentMatrix_eq_literalDescent hP]
    exact literalDescent_mul_constantModes
  · have hPrincipal : descentPrincipal caseTwo .upper = Upper.Descent.candidateK := by
      ext i j
      rw [descentPrincipal_apply, descentMatrix_eq_literalDescent hP]
      exact literalDescent_castSucc_apply i j
    rw [hPrincipal]
    exact Upper.Descent.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge
