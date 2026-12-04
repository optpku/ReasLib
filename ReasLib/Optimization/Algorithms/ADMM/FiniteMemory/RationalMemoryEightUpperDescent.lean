/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperEndpointMatrixLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperDescentMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalFullDescentMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperEndpointSupply
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperDescentPivots
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperDescentEntries
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Upper-endpoint descent for the memory-eight certificates

At `47 / 25` and `377 / 200`, the difference of the symmetrized previous and
current storage embeddings, less the supply matrix, equals the tabulated
descent matrix. Once the reconstructed storage agrees with its table, the
reconstructed descent matrix annihilates both constant modes and all unpivoted
LDL pivots of its leading principal block exceed `1 / 10000000`.
-/

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the memory-eight ADMM upper endpoint `47/25`, the symmetrized previous
storage padding minus the symmetrized current storage padding and the literal
supply matrix equals the literal descent matrix entrywise. -/
theorem padded_sub_supply_eq_literalDescent (i j : Fin 10 × Fin 2) :
    (previousPadding literalP i j + previousPadding literalP j i) / 2 -
      (currentPadding literalP i j + currentPadding literalP j i) / 2 -
      literalQ i j = literalDescent i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The rational descent matrix at the memory-eight ADMM upper endpoint
`47/25` annihilates both stacked constant modes. -/
theorem literalDescent_mul_constantModes : literalDescent * constantModes 10 = 0 := by
  ext ⟨i, a⟩ b
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the memory-eight ADMM upper endpoint `47/25`, the leading principal
block of the literal descent matrix agrees entrywise with the upper descent
candidate under `Fin.castSucc` on both lag coordinates. -/
theorem literalDescent_castSucc_apply (i j : Fin 9 × Fin 2) :
    literalDescent (i.1.castSucc, i.2) (j.1.castSucc, j.2) =
      RationalCertificates.CaseThree.Upper.Descent.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

/-- At the memory-eight ADMM upper endpoint `47/25`, if the reconstructed storage
matrix equals the literal storage matrix, the reconstructed descent matrix
equals the literal descent matrix. -/
theorem descentMatrix_eq_literalDescent (hP : storageMatrix caseThree .upper = literalP) :
    descentMatrix caseThree .upper = literalDescent := by
  ext i j
  rw [descentMatrix_factored, hP, supplyMatrix_eq]
  exact padded_sub_supply_eq_literalDescent i j

/-- At the memory-eight ADMM upper endpoint `47/25`, if the reconstructed storage
matrix equals the literal storage matrix, the reconstructed descent matrix
annihilates both stacked constant modes and every unpivoted LDL pivot of its
leading principal block strictly exceeds `1 / 10000000`. -/
theorem descentMatrix_kernel_and_positivePivots (hP : storageMatrix caseThree .upper = literalP) :
    descentMatrix caseThree .upper * constantModes 10 = 0 ∧
      PositivePivots (1 / 10000000) (descentPrincipal caseThree .upper) := by
  constructor
  · rw [descentMatrix_eq_literalDescent hP]
    exact literalDescent_mul_constantModes
  · have hPrincipal : descentPrincipal caseThree .upper = Upper.Descent.candidateK := by
      ext i j
      rw [descentPrincipal_apply, descentMatrix_eq_literalDescent hP]
      exact literalDescent_castSucc_apply i j
    rw [hPrincipal]
    exact Upper.Descent.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the memory-eight ADMM endpoint `377/200`, the symmetrized previous storage
padding minus the symmetrized current storage padding and the supply matrix equals
the literal descent matrix entrywise. -/
theorem padded_sub_supply_eq_literalDescent (i j : Fin 10 × Fin 2) :
    (previousPadding Pilot.literalP i j + previousPadding Pilot.literalP j i) / 2 -
      (currentPadding Pilot.literalP i j + currentPadding Pilot.literalP j i) / 2 -
      Pilot.literalQ i j = literalDescent i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The full rational descent matrix at the memory-eight ADMM endpoint `377/200`
annihilates both stacked constant modes. -/
theorem literalDescent_mul_constantModes : literalDescent * constantModes 10 = 0 := by
  ext ⟨i, a⟩ b
  rw [Reconstruction.mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The leading principal block of the rational descent matrix at the memory-eight
ADMM endpoint `377/200` agrees entrywise with the descent candidate when both lag
coordinates are embedded by `Fin.castSucc` and the scalar coordinates are fixed. -/
theorem cachedDescentPrincipal (i j : Fin 9 × Fin 2) :
    literalDescent (i.1.castSucc, i.2) (j.1.castSucc, j.2) = Upper.Descent.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

/-- At the memory-eight ADMM upper endpoint `377/200`, if the reconstructed storage
matrix equals the literal storage matrix, the reconstructed descent matrix
equals the literal descent matrix. -/
theorem descentMatrix_eq_literalDescent (hP : storageMatrix caseFour .upper = Pilot.literalP) :
    descentMatrix caseFour .upper = literalDescent := by
  ext i j
  rw [descentMatrix_factored, hP, supplyMatrix_eq]
  exact padded_sub_supply_eq_literalDescent i j

/-- At the memory-eight ADMM upper endpoint `377/200`, if the reconstructed storage
matrix equals the literal storage matrix, the reconstructed descent matrix
annihilates both stacked constant modes and every unpivoted LDL pivot of its
leading principal block strictly exceeds `1 / 10000000`. -/
theorem descentMatrix_kernel_and_positivePivots
    (hP : storageMatrix caseFour .upper = Pilot.literalP) :
    descentMatrix caseFour .upper * constantModes 10 = 0 ∧
      PositivePivots (1 / 10000000) (descentPrincipal caseFour .upper) := by
  constructor
  · rw [descentMatrix_eq_literalDescent hP]
    exact literalDescent_mul_constantModes
  · have hPrincipal : descentPrincipal caseFour .upper = Upper.Descent.candidateK := by
      ext i j
      rw [descentPrincipal_apply, descentMatrix_eq_literalDescent hP]
      exact cachedDescentPrincipal i j
    rw [hPrincipal]
    exact Upper.Descent.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge
