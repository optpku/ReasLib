/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerDescentMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointSupply
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerDescentPivots
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Memory-six descent at the lower endpoint

The rational descent table is the difference of the symmetrized previous
and current storage embeddings minus the supply matrix. When the
reconstructed storage equals the tabulated storage, the descent matrix
annihilates the two constant modes and its leading principal block has
LDL pivots greater than `1 / 10000000`.
-/

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the memory-six ADMM lower endpoint, the symmetrized previous storage
padding minus the symmetrized current storage padding and the supply matrix
equals the literal rational descent matrix entrywise. -/
theorem padded_sub_supply_eq_literalDescent (i j : Fin 8 × Fin 2) :
    (previousPadding literalP i j + previousPadding literalP j i) / 2 -
      (currentPadding literalP i j + currentPadding literalP j i) / 2 -
      literalQ i j = literalDescent i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The literal rational descent matrix at the memory-six ADMM lower endpoint
annihilates both stacked constant modes. -/
theorem literalDescent_mul_constantModes : literalDescent * constantModes 8 = 0 := by
  ext ⟨i, a⟩ b
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The leading principal block of the memory-six ADMM lower-endpoint descent
matrix agrees entrywise with the rational descent candidate when both lag
coordinates are embedded by `Fin.castSucc`. -/
theorem literalDescent_castSucc_apply (i j : Fin 7 × Fin 2) :
    literalDescent (i.1.castSucc, i.2) (j.1.castSucc, j.2) =
      ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Descent.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

/-- If the reconstructed storage matrix at the memory-six ADMM lower endpoint
equals the literal storage matrix, the reconstructed descent matrix equals the
literal rational descent matrix. -/
theorem descentMatrix_eq_literalDescent (hP : storageMatrix caseTwo .lower = literalP) :
    descentMatrix caseTwo .lower = literalDescent := by
  ext i j
  rw [descentMatrix_factored, hP, supplyMatrix_eq_literalQ]
  exact padded_sub_supply_eq_literalDescent i j

/-- If the reconstructed storage matrix at the memory-six ADMM lower endpoint
equals the literal storage matrix, the descent matrix annihilates both stacked
constant modes, and every unpivoted LDL pivot of its leading principal block
strictly exceeds `1 / 10000000`. -/
theorem descentMatrix_kernel_and_positivePivots (hP : storageMatrix caseTwo .lower = literalP) :
    descentMatrix caseTwo .lower * constantModes 8 = 0 ∧
      PositivePivots (1 / 10000000) (descentPrincipal caseTwo .lower) := by
  constructor
  · rw [descentMatrix_eq_literalDescent hP]
    exact literalDescent_mul_constantModes
  · have principal : descentPrincipal caseTwo .lower = Lower.Descent.candidateK := by
      ext i j
      rw [descentPrincipal_apply, descentMatrix_eq_literalDescent hP]
      exact literalDescent_castSucc_apply i j
    rw [principal]
    exact Lower.Descent.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge
