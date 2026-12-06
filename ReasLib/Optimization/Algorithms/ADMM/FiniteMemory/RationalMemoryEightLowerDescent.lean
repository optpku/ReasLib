/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.LowerDescentEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointSupply
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerDescentPivots
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Memory-eight descent at the lower endpoints

At `187/100` and `47/25`, subtracting the current padded storage form and
the supply form from the previous padded storage form gives the tabulated
descent matrix, provided the reconstructed storage matrix agrees with
its table. Both constant modes lie in the kernel, and the leading
principal block has LDL pivots greater than `1 / 10000000`.
-/

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the memory-eight ADMM endpoint `187/100`, the symmetrized previous
storage padding minus the symmetrized current storage padding and the supply
matrix equals the literal descent matrix entrywise. -/
theorem padded_sub_supply_eq_literalDescent (i j : Fin 10 × Fin 2) :
    (previousPadding literalP i j + previousPadding literalP j i) / 2 -
      (currentPadding literalP i j + currentPadding literalP j i) / 2 -
      literalQ i j = literalDescent i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The 20-by-20 rational descent matrix at the memory-eight ADMM endpoint
`187/100` annihilates both stacked constant modes. -/
theorem literalDescent_mul_constantModes : literalDescent * constantModes 10 = 0 := by
  ext ⟨i, a⟩ b
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The leading 18-by-18 principal block of the memory-eight ADMM descent
matrix at `187/100` agrees entrywise with the rational descent candidate
when both lag coordinates are embedded by `Fin.castSucc`. -/
theorem literalDescent_castSucc_apply (i j : Fin 9 × Fin 2) :
    literalDescent (i.1.castSucc, i.2) (j.1.castSucc, j.2) = Lower.Descent.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

/-- If the reconstructed storage matrix for the memory-eight ADMM certificate at
the lower endpoint `187/100` equals the literal storage matrix, the reconstructed
descent matrix equals the literal descent matrix. -/
theorem descentMatrix_eq_literalDescent
    (hP : storageMatrix caseThree .lower = literalP) :
    descentMatrix caseThree .lower = literalDescent := by
  ext i j
  rw [descentMatrix_factored, hP, supplyMatrix_eq]
  exact padded_sub_supply_eq_literalDescent i j

/-- If the reconstructed storage matrix for the memory-eight ADMM certificate at
the lower endpoint `187/100` equals the literal storage matrix, the reconstructed
descent matrix annihilates both stacked constant modes and every unpivoted LDL
pivot of its leading principal block strictly exceeds `1 / 10000000`. -/
theorem descentMatrix_kernel_and_positivePivots
    (hP : storageMatrix caseThree .lower = literalP) :
    descentMatrix caseThree .lower * constantModes 10 = 0 ∧
      PositivePivots (1 / 10000000) (descentPrincipal caseThree .lower) := by
  constructor
  · rw [descentMatrix_eq_literalDescent hP]
    exact literalDescent_mul_constantModes
  · have hPrincipal : descentPrincipal caseThree .lower = Lower.Descent.candidateK := by
      ext i j
      rw [descentPrincipal_apply, descentMatrix_eq_literalDescent hP]
      exact literalDescent_castSucc_apply i j
    rw [hPrincipal]
    exact Lower.Descent.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the memory-eight ADMM endpoint `47/25`, the symmetrized previous
storage padding minus the symmetrized current storage padding and the supply
matrix equals the literal descent matrix entrywise. -/
theorem padded_sub_supply_eq_literalDescent (i j : Fin 10 × Fin 2) :
    (previousPadding literalP i j + previousPadding literalP j i) / 2 -
      (currentPadding literalP i j + currentPadding literalP j i) / 2 -
      literalQ i j = literalDescent i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The 20-by-20 rational descent matrix at the memory-eight ADMM endpoint
`47/25` annihilates both stacked constant modes. -/
theorem literalDescent_mul_constantModes : literalDescent * constantModes 10 = 0 := by
  ext ⟨i, a⟩ b
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The leading 18-by-18 principal block of the memory-eight ADMM descent
matrix at `47/25` agrees entrywise with the rational descent candidate
when both lag coordinates are embedded by `Fin.castSucc`. -/
theorem literalDescent_castSucc_apply (i j : Fin 9 × Fin 2) :
    literalDescent (i.1.castSucc, i.2) (j.1.castSucc, j.2) = Lower.Descent.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

/-- If the reconstructed storage matrix for the memory-eight ADMM certificate at
the lower endpoint `47/25` equals the literal storage matrix, the reconstructed
descent matrix equals the literal descent matrix. -/
theorem descentMatrix_eq_literalDescent
    (hP : storageMatrix caseFour .lower = literalP) :
    descentMatrix caseFour .lower = literalDescent := by
  ext i j
  rw [descentMatrix_factored, hP, supplyMatrix_eq]
  exact padded_sub_supply_eq_literalDescent i j

/-- If the reconstructed storage matrix for the memory-eight ADMM certificate at
the lower endpoint `47/25` equals the literal storage matrix, the reconstructed
descent matrix annihilates both stacked constant modes and every unpivoted LDL
pivot of its leading principal block strictly exceeds `1 / 10000000`. -/
theorem descentMatrix_kernel_and_positivePivots
    (hP : storageMatrix caseFour .lower = literalP) :
    descentMatrix caseFour .lower * constantModes 10 = 0 ∧
      PositivePivots (1 / 10000000) (descentPrincipal caseFour .lower) := by
  constructor
  · rw [descentMatrix_eq_literalDescent hP]
    exact literalDescent_mul_constantModes
  · have hPrincipal : descentPrincipal caseFour .lower = Lower.Descent.candidateK := by
      ext i j
      rw [descentPrincipal_apply, descentMatrix_eq_literalDescent hP]
      exact literalDescent_castSucc_apply i j
    rw [hPrincipal]
    exact Lower.Descent.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge
