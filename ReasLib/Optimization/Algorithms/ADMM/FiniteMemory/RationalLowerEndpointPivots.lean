/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixArithmetic
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerPivots
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixPivots
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMoments
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateStorage
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMoments
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalInterpolationWeights
import Mathlib.Tactic.SimpRw

/-!
# Positive pivots for lower-endpoint certificate matrices

At the four lower endpoints, the reconstructed matrices agree with their rational
candidates. These identities transfer positivity of every pivot in the exact
unpivoted LDL recurrence from the candidates to the reconstructed matrices. The
four certificates have memory lengths two, six, eight, and eight, respectively.
-/

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The reconstructed lower matrix at the lower endpoint `3 / 2` of the memory-two
rational ADMM certificate equals the exact candidate matrix used in the LDL recurrence. -/
theorem lowerMatrix_eq_candidate :
    lowerMatrix caseOne .lower = CaseOne.Lower.Lower.candidateK := by
  ext i j
  rw [lowerMatrix_factored, storage_eq]
  simp_rw [caseOne_reconstructMu_eq_literal]
  rw [interpolation_gap_factored]
  simp_rw [caseOneUpper_interpolationMoment_eq_literal]
  exact lowerEntry_eq_candidate i j

/-- Every pivot in the exact unpivoted LDL recurrence of the reconstructed lower matrix
at `3 / 2` in the memory-two rational ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem lowerMatrix_positivePivots :
    PositivePivots (1 / 10000000) (lowerMatrix caseOne .lower) := by
  rw [lowerMatrix_eq_candidate]
  exact CaseOne.Lower.Lower.candidatePositive

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The reconstructed lower matrix at the lower endpoint `17 / 10` of the memory-six
rational ADMM certificate equals the exact candidate matrix used in the LDL recurrence. -/
theorem lowerMatrix_eq_candidate :
    lowerMatrix caseTwo .lower = CaseTwo.Lower.Lower.candidateK := by
  ext i j
  rw [lowerMatrix_factored, storage_eq]
  simp_rw [caseTwo_reconstructMu_eq_literal]
  rw [interpolation_gap_factored]
  simp_rw [interpolationMoment_literalMu]
  exact lowerEntry_eq_candidate i j

/-- Every pivot in the exact unpivoted LDL recurrence of the reconstructed lower matrix at
the lower endpoint of the memory-six rational ADMM certificate strictly exceeds
`1 / 10000000`. -/
theorem lowerMatrix_positivePivots :
    PositivePivots (1 / 10000000) (lowerMatrix caseTwo .lower) := by
  rw [lowerMatrix_eq_candidate]
  exact CaseTwo.Lower.Lower.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The reconstructed lower matrix at the lower endpoint `187 / 100` of the memory-eight
rational ADMM certificate equals the exact candidate matrix used in the LDL recurrence. -/
theorem lowerMatrix_eq_candidate :
    lowerMatrix caseThree .lower = CaseThree.Lower.Lower.candidateK := by
  ext i j
  rw [lowerMatrix_factored, storage_eq]
  have hWeight (b : Block) (a d : Option (Fin 8)) :
      reconstructMu caseThree b a d = literalMu b a d :=
    caseThree_reconstructMu_eq_upper_literal b a d
  simp_rw [hWeight]
  rw [interpolation_gap_factored]
  have hMoment (b : Block) (d : Option (Fin 8)) (k : Fin 9 × Fin 2) :
      interpolationMoment literalMu b d k = literalMoment b d k :=
    caseThreeUpper_interpolationMoment_eq_literal b d k
  simp_rw [hMoment]
  exact lowerEntry_eq_candidate i j

/-- Every pivot in the exact unpivoted LDL recurrence of the reconstructed lower matrix at
`187 / 100` in the memory-eight rational ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem lowerMatrix_positivePivots :
    PositivePivots (1 / 10000000) (lowerMatrix caseThree .lower) := by
  rw [lowerMatrix_eq_candidate]
  exact CaseThree.Lower.Lower.positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

open MatrixAssembly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The reconstructed lower matrix at the lower endpoint `47 / 25` of the memory-eight
rational ADMM certificate equals the exact candidate matrix used in the LDL recurrence. -/
theorem lowerMatrix_eq_candidate :
    lowerMatrix caseFour .lower = CaseFour.Lower.Lower.candidateK := by
  ext i j
  rw [lowerMatrix_factored, storage_eq]
  simp_rw [caseFour_reconstructMu_eq_literal]
  rw [interpolation_gap_factored]
  have hMoment (b : Block) (d : Option (Fin 8)) (k : Fin 9 × Fin 2) :
      interpolationMoment literalMu b d k = CaseFour.Upper.MatrixBridge.literalMoment b d k :=
    caseFourUpper_interpolationMoment_eq_literal b d k
  simp_rw [hMoment]
  exact lowerEntry_eq_candidate i j

/-- Every pivot in the exact unpivoted LDL recurrence of the reconstructed lower matrix at
`47 / 25` in the memory-eight rational ADMM certificate strictly exceeds `1 / 10000000`. -/
theorem lowerMatrix_positivePivots :
    PositivePivots (1 / 10000000) (lowerMatrix caseFour .lower) := by
  rw [lowerMatrix_eq_candidate]
  exact CaseFour.Lower.Lower.candidate_positivePivots

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge
