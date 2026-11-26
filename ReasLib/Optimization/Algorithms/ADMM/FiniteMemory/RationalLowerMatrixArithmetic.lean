/-
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMoments
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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
