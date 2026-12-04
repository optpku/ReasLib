/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseFourLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperEndpointMatrixLookups
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Constant-mode actions for rational ADMM certificates

For each of the four finite-memory ADMM certificate cases, this file proves that
applying the assembled supply matrix to the two constant modes at either parameter
endpoint gives the tabulated rational action matrix. The cases have memory lengths
two, six, eight, and eight, with sixteen, thirty-two, forty, and forty action entries
at each endpoint, respectively.

The equalities are checked entry by entry using the formulas for the two
constant-mode columns and exact rational arithmetic.
-/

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

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in

/-- At the lower endpoint `47/25` of the memory-eight ADMM certificate, the
supply matrix acting on the two constant modes agrees with all forty exact
rational entries of the tabulated action matrix. -/
theorem supplyConstantModes_eq_literal :
    supplyConstantModes caseFour (endpointGamma caseFour .lower) = literalAction := by
  apply Matrix.ext
  rintro ⟨i, a⟩ b
  fin_cases b
  · change supplyConstantModes caseFour (endpointGamma caseFour .lower) (i, a) 0 =
      literalAction (i, a) 0
    rw [supplyConstantModes_zero]
    fin_cases i <;> fin_cases a <;> simp (disch := decide) <;> norm_num
  · change supplyConstantModes caseFour (endpointGamma caseFour .lower) (i, a) 1 =
      literalAction (i, a) 1
    rw [supplyConstantModes_one]
    fin_cases i <;> fin_cases a <;>
      simp (disch := decide) [sum_block, Fin.sum_univ_succ, actionLag,
        ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in

/-- At the upper endpoint `47/25` of the memory-eight ADMM certificate, the
supply matrix acting on the two constant modes agrees with all forty exact
rational entries of the tabulated action matrix. -/
theorem supplyConstantModes_eq_literal :
    supplyConstantModes caseThree (endpointGamma caseThree .upper) = literalAction := by
  apply Matrix.ext
  rintro ⟨i, a⟩ b
  fin_cases b
  · change supplyConstantModes caseThree (endpointGamma caseThree .upper) (i, a) 0 =
      literalAction (i, a) 0
    rw [supplyConstantModes_zero]
    fin_cases i <;> fin_cases a <;> simp (disch := decide) <;> norm_num
  · change supplyConstantModes caseThree (endpointGamma caseThree .upper) (i, a) 1 =
      literalAction (i, a) 1
    rw [supplyConstantModes_one]
    fin_cases i <;> fin_cases a <;>
      simp (disch := decide) [sum_block, Fin.sum_univ_succ, actionLag,
        ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in

/-- At the upper endpoint `377/200` of the memory-eight ADMM certificate, the
supply matrix acting on the two constant modes agrees with all forty exact
rational entries of the tabulated action matrix. -/
theorem supplyConstantModes_eq_literal :
    supplyConstantModes caseFour (endpointGamma caseFour .upper) =
      _root_.ADMM.FiniteMemory.Reconstruction.Pilot.literalAction := by
  apply Matrix.ext
  rintro ⟨i, a⟩ b
  fin_cases b
  · change supplyConstantModes caseFour (endpointGamma caseFour .upper) (i, a) 0 =
      _root_.ADMM.FiniteMemory.Reconstruction.Pilot.literalAction (i, a) 0
    rw [supplyConstantModes_zero]
    fin_cases i <;> fin_cases a <;> simp (disch := decide) <;> norm_num
  · change supplyConstantModes caseFour (endpointGamma caseFour .upper) (i, a) 1 =
      _root_.ADMM.FiniteMemory.Reconstruction.Pilot.literalAction (i, a) 1
    rw [supplyConstantModes_one]
    fin_cases i <;> fin_cases a <;>
      simp (disch := decide) [sum_block, Fin.sum_univ_succ, actionLag,
        ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in

/-- At the upper endpoint `187/100` of the memory-six ADMM certificate, the two
constant-mode columns of the supply matrix agree with all thirty-two exact
rational entries of the tabulated action matrix. -/
theorem supplyConstantModes_eq_literal :
    supplyConstantModes caseTwo (endpointGamma caseTwo .upper) = literalAction := by
  apply Matrix.ext
  rintro ⟨i, a⟩ b
  fin_cases b
  · change supplyConstantModes caseTwo (endpointGamma caseTwo .upper) (i, a) 0 =
      literalAction (i, a) 0
    rw [supplyConstantModes_zero]
    fin_cases i <;> fin_cases a <;> simp (disch := decide) <;> norm_num
  · change supplyConstantModes caseTwo (endpointGamma caseTwo .upper) (i, a) 1 =
      literalAction (i, a) 1
    rw [supplyConstantModes_one]
    fin_cases i <;> fin_cases a <;>
      simp (disch := decide) [sum_block, Fin.sum_univ_succ, actionLag,
        ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in

/-- At the lower endpoint `187/100` of the memory-eight ADMM certificate, the
supply matrix acting on the two constant modes agrees with all forty exact
rational entries of the tabulated action matrix. -/
theorem supplyConstantModes_eq_literal :
    supplyConstantModes caseThree (endpointGamma caseThree .lower) = literalAction := by
  apply Matrix.ext
  rintro ⟨i, a⟩ b
  fin_cases b
  · change supplyConstantModes caseThree (endpointGamma caseThree .lower) (i, a) 0 =
      literalAction (i, a) 0
    rw [supplyConstantModes_zero]
    fin_cases i <;> fin_cases a <;> simp (disch := decide) <;> norm_num
  · change supplyConstantModes caseThree (endpointGamma caseThree .lower) (i, a) 1 =
      literalAction (i, a) 1
    rw [supplyConstantModes_one]
    fin_cases i <;> fin_cases a <;>
      simp (disch := decide) [sum_block, Fin.sum_univ_succ, actionLag,
        ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in

/-- At the lower endpoint `17/10` of the memory-six ADMM certificate, the
supply matrix acting on the two constant modes agrees with all thirty-two exact
rational entries of the tabulated action matrix. -/
theorem supplyConstantModes_eq_literal :
    supplyConstantModes caseTwo (endpointGamma caseTwo .lower) = literalAction := by
  apply Matrix.ext
  rintro ⟨i, a⟩ b
  fin_cases b
  · change supplyConstantModes caseTwo (endpointGamma caseTwo .lower) (i, a) 0 =
      literalAction (i, a) 0
    rw [supplyConstantModes_zero]
    fin_cases i <;> fin_cases a <;> simp (disch := decide) <;> norm_num
  · change supplyConstantModes caseTwo (endpointGamma caseTwo .lower) (i, a) 1 =
      literalAction (i, a) 1
    rw [supplyConstantModes_one]
    fin_cases i <;> fin_cases a <;>
      simp (disch := decide) [sum_block, Fin.sum_univ_succ, actionLag,
        ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in

/-- At the lower endpoint `3/2` of the memory-two ADMM certificate, the supply
matrix acting on the two constant modes agrees with all sixteen exact rational
entries of the tabulated action matrix. -/
theorem supplyConstantModes_eq_literal :
    supplyConstantModes caseOne (endpointGamma caseOne .lower) = literalAction := by
  apply Matrix.ext
  rintro ⟨i, a⟩ b
  fin_cases b
  · change supplyConstantModes caseOne (endpointGamma caseOne .lower) (i, a) 0 =
      literalAction (i, a) 0
    rw [supplyConstantModes_zero]
    fin_cases i <;> fin_cases a <;> simp (disch := decide) <;> norm_num <;> decide +kernel
  · change supplyConstantModes caseOne (endpointGamma caseOne .lower) (i, a) 1 =
      literalAction (i, a) 1
    rw [supplyConstantModes_one]
    fin_cases i <;> fin_cases a <;>
      simp (disch := decide) [sum_block, Fin.sum_univ_succ, actionLag,
        ADMM.FiniteMemory.graphPosition, ADMM.FiniteMemory.residual] <;> norm_num <;> decide +kernel

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge
