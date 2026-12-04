/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseFourLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryTwoLowerEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMoments
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixData
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperEndpointMatrixLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalInterpolationMoments
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Entrywise verification of the lower certificate matrices

At both endpoints of each of the four certificates, the lower matrix entries
are checked against the rational candidates used for LDL elimination. Each
entry starts with the symmetrized storage coefficient and subtracts the
interpolation correction, expressed using tabulated moments, and the
`ζ`-weighted current-pair coefficient.
-/

open scoped BigOperators

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the upper endpoint `17 / 10` of the memory-two certificate, the symmetrized literal
storage entry minus the factored interpolation correction from the literal moments and the
`ζ`-weighted current-pair entry is exactly the corresponding entry of the lower LDL candidate. -/
public theorem lowerEntry_eq_candidate (i j : Fin 3 × Fin 2) :
    (literalP i j + literalP j i) / 2 -
      (∑ b : Block, ∑ d : Option (Fin 2),
        -(interpolationNormal (endpointGamma caseOne .upper) b d (unitVector i) *
            literalMoment b d j +
          interpolationNormal (endpointGamma caseOne .upper) b d (unitVector j) *
            literalMoment b d i) / 2) -
      caseOne.zeta * currentPairMatrix 2 i j = Lower.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, d⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases d <;>
    simp [sum_block, Fintype.sum_option, Fin.sum_univ_succ, interpolationNormal,
      interpolationPosition, currentPairMatrix_apply] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the lower endpoint `3 / 2` of the memory-two certificate, the symmetrized literal
storage entry minus the factored interpolation correction from the literal moments and the
`ζ`-weighted current-pair entry equals the corresponding entry of the lower LDL candidate. -/
public theorem lowerEntry_eq_candidate (i j : Fin 3 × Fin 2) :
    (literalP i j + literalP j i) / 2 -
      (∑ b : Block, ∑ d : Option (Fin 2),
        -(interpolationNormal (endpointGamma caseOne .lower) b d (unitVector i) *
            _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge.literalMoment
              b d j +
          interpolationNormal (endpointGamma caseOne .lower) b d (unitVector j) *
            _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge.literalMoment
              b d i) / 2) -
      caseOne.zeta * currentPairMatrix 2 i j =
        _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Lower.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, d⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases d <;>
    simp [sum_block, Fintype.sum_option, Fin.sum_univ_succ, interpolationNormal,
      interpolationPosition, currentPairMatrix_apply] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the lower endpoint of the memory-six certificate, the symmetrized literal storage
entry minus the interpolation correction from the literal moments and the `ζ`-weighted
current-pair entry equals the corresponding entry of the lower LDL candidate. -/
public theorem lowerEntry_eq_candidate (i j : Fin 7 × Fin 2) :
    (literalP i j + literalP j i) / 2 -
      (∑ b : Block, ∑ d : Option (Fin 6),
        -(interpolationNormal (endpointGamma caseTwo .lower) b d (unitVector i) *
            literalMoment b d j +
          interpolationNormal (endpointGamma caseTwo .lower) b d (unitVector j) *
            literalMoment b d i) / 2) -
      caseTwo.zeta * currentPairMatrix 6 i j =
        ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Lower.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, d⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases d <;>
    simp [sum_block, Fintype.sum_option, Fin.sum_univ_succ, interpolationNormal,
      interpolationPosition, currentPairMatrix_apply] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge


namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the upper endpoint `187 / 100` of the memory-six certificate, the symmetrized literal
storage entry minus the interpolation correction from the literal moments and the
`ζ`-weighted current-pair entry equals the corresponding entry of the lower LDL candidate. -/
public theorem lowerEntry_eq_candidate (i j : Fin 7 × Fin 2) :
    (literalP i j + literalP j i) / 2 -
      (∑ b : Block, ∑ d : Option (Fin 6),
        -(interpolationNormal (endpointGamma caseTwo .upper) b d (unitVector i) *
          _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge.literalMoment b d j +
          interpolationNormal (endpointGamma caseTwo .upper) b d (unitVector j) *
          _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge.literalMoment b d i) / 2) -
      caseTwo.zeta * currentPairMatrix 6 i j =
        ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Lower.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, d⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases d <;>
    simp [sum_block, Fintype.sum_option, Fin.sum_univ_succ, interpolationNormal,
      interpolationPosition, currentPairMatrix_apply] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge


namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the upper endpoint `47 / 25` of the memory-eight certificate, the symmetrized literal
storage entry minus the factored interpolation correction from the literal moments and the
`ζ`-weighted current-pair entry equals the corresponding entry of the lower LDL candidate. -/
public theorem lowerEntry_eq_candidate (i j : Fin 9 × Fin 2) :
    (literalP i j + literalP j i) / 2 -
      (∑ b : Block, ∑ d : Option (Fin 8),
        -(interpolationNormal (endpointGamma caseThree .upper) b d (unitVector i) *
            literalMoment b d j +
          interpolationNormal (endpointGamma caseThree .upper) b d (unitVector j) *
            literalMoment b d i) / 2) -
      caseThree.zeta * currentPairMatrix 8 i j = Lower.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, d⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases d <;>
    simp [sum_block, Fintype.sum_option, Fin.sum_univ_succ, interpolationNormal,
      interpolationPosition, currentPairMatrix_apply] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge


namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the lower endpoint `187 / 100` of the memory-eight certificate, the symmetrized
literal storage entry minus the factored interpolation correction from the literal moments
and the `ζ`-weighted current-pair entry equals the corresponding entry of the lower LDL candidate. -/
public theorem lowerEntry_eq_candidate (i j : Fin 9 × Fin 2) :
    (literalP i j + literalP j i) / 2 -
      (∑ b : Block, ∑ d : Option (Fin 8),
        -(interpolationNormal (endpointGamma caseThree .lower) b d (unitVector i) *
            literalMoment b d j +
          interpolationNormal (endpointGamma caseThree .lower) b d (unitVector j) *
            literalMoment b d i) / 2) -
      caseThree.zeta * currentPairMatrix 8 i j =
        CaseThree.Lower.Lower.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, d⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases d <;>
    simp [sum_block, Fintype.sum_option, Fin.sum_univ_succ, interpolationNormal,
      interpolationPosition, currentPairMatrix_apply] <;> norm_num

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge


namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the upper endpoint `377 / 200` of the memory-eight certificate, the symmetrized literal
storage entry minus the factored interpolation correction from the literal moments and the
`ζ`-weighted current-pair entry equals the corresponding entry of the lower LDL candidate. -/
public theorem lowerEntry_eq_candidate (i j : Fin 9 × Fin 2) :
    (Pilot.literalP i j + Pilot.literalP j i) / 2 -
      (∑ b : Block, ∑ d : Option (Fin 8),
        -(interpolationNormal (endpointGamma caseFour .upper) b d (unitVector i) *
            literalMoment b d j +
          interpolationNormal (endpointGamma caseFour .upper) b d (unitVector j) *
            literalMoment b d i) / 2) -
      caseFour.zeta * currentPairMatrix 8 i j = Pilot.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, d⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases d <;>
    decide +kernel

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge


namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- At the lower endpoint `47 / 25` of the memory-eight certificate, the symmetrized literal
storage entry minus the factored interpolation correction from the literal moments and the
`ζ`-weighted current-pair entry equals the corresponding entry of the lower LDL candidate. -/
public theorem lowerEntry_eq_candidate (i j : Fin 9 × Fin 2) :
    (literalP i j + literalP j i) / 2 -
      (∑ b : Block, ∑ d : Option (Fin 8),
        -(interpolationNormal (endpointGamma caseFour .lower) b d (unitVector i) *
            CaseFour.Upper.MatrixBridge.literalMoment b d j +
          interpolationNormal (endpointGamma caseFour .lower) b d (unitVector j) *
            CaseFour.Upper.MatrixBridge.literalMoment b d i) / 2) -
      caseFour.zeta * currentPairMatrix 8 i j = CaseFour.Lower.Lower.candidateK i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, d⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases d <;>
    decide +kernel

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge
