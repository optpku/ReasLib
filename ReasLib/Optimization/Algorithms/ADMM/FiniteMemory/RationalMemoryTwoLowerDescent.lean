module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryTwoLowerEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge
