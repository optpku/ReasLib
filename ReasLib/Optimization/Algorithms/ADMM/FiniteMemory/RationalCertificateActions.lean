module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in

/-- At the upper endpoint of the memory-two ADMM certificate, the supply matrix
acting on the two constant modes agrees with all sixteen exact rational entries
of the tabulated action matrix. -/
theorem supplyConstantModes_eq_literal :
    supplyConstantModes caseOne (endpointGamma caseOne .upper) = literalAction := by
  apply Matrix.ext
  rintro ⟨i, a⟩ b
  fin_cases b
  · change supplyConstantModes caseOne (endpointGamma caseOne .upper) (i, a) 0 =
      literalAction (i, a) 0
    rw [supplyConstantModes_zero]
    fin_cases i <;> fin_cases a <;> simp (disch := decide) <;> norm_num
  · change supplyConstantModes caseOne (endpointGamma caseOne .upper) (i, a) 1 =
      literalAction (i, a) 1
    rw [supplyConstantModes_one]
    fin_cases i <;> fin_cases a <;>
      simp (disch := decide) [sum_block, Fin.sum_univ_succ, actionLag,
        ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge
