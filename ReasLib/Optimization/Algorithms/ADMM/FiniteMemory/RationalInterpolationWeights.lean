/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseThreeInterpolationWeights

/-!
# Nonnegativity of rational interpolation weights

For the memory-two, memory-six, and two memory-eight certificates, the reconstructed
weights agree with exact rational tables. In both function blocks the resulting
weights are nonnegative for every ordered pair of interpolation sites, including
diagonal pairs and pairs involving the origin.
-/

public section

namespace ADMM.FiniteMemory.Reconstruction

/-- Every reconstructed interpolation weight for the memory-two rational ADMM certificate
equals its exact rational candidate, with `none` denoting the origin on either axis. -/
theorem caseOne_reconstructMu_eq_literal (b : Block) (a d : Option (Fin 2)) :
    reconstructMu caseOne b a d =
      _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge.literalMu b a d := by
  revert b a d
  decide +kernel

/-- Every reconstructed interpolation weight for the memory-two rational ADMM certificate
is nonnegative in both blocks, including weights indexed by the origin. -/
theorem caseOne_reconstructMu_nonneg (b : Block) (a d : Option (Fin 2)) :
    0 ≤ reconstructMu caseOne b a d := by
  rw [caseOne_reconstructMu_eq_literal]
  revert b a d
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- For the memory-six rational ADMM certificate on `[17/10, 187/100]`, every reconstructed
interpolation weight equals its exact rational table entry. The equality holds in both blocks,
including diagonal entries and the origin on either axis. -/
theorem caseTwo_reconstructMu_eq_literal (b : Block) (a d : Option (Fin 6)) :
    reconstructMu caseTwo b a d =
      RationalCertificates.CaseTwo.Lower.MatrixBridge.literalMu b a d := by
  revert b a d
  decide +kernel

namespace RationalCertificates.CaseTwo.Lower.MatrixBridge

/-- For the memory-six rational ADMM certificate on `[17/10, 187/100]`, every reconstructed
interpolation weight is nonnegative in ℚ, including diagonal and origin entries in both blocks. -/
theorem mu_nonneg (b : Block) (a d : Option (Fin 6)) :
    0 ≤ reconstructMu caseTwo b a d := by
  rw [caseTwo_reconstructMu_eq_literal]
  revert b a d
  decide +kernel

end RationalCertificates.CaseTwo.Lower.MatrixBridge

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- In each block, every reconstructed interpolation weight for the memory-eight rational
ADMM certificate equals its exact lower-endpoint candidate, including the origin and diagonal
entries. -/
theorem caseFour_reconstructMu_eq_literal (b : Block) (a d : Option (Fin 8)) :
    reconstructMu caseFour b a d =
      RationalCertificates.CaseFour.Lower.MatrixBridge.literalMu b a d := by
  revert b a d
  decide +kernel

/-- Every reconstructed interpolation weight for the memory-eight rational ADMM certificate
is nonnegative in both blocks, including weights indexed by the origin. -/
theorem caseFour_reconstructMu_nonneg (b : Block) (a d : Option (Fin 8)) :
    0 ≤ reconstructMu caseFour b a d := by
  rw [caseFour_reconstructMu_eq_literal]
  revert b a d
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- For the memory-eight rational ADMM certificate on `[187/100, 47/25]`, every
reconstructed interpolation weight equals its exact entry in the shared table.
The equality holds in both blocks, including origin and diagonal entries. -/
theorem caseThree_reconstructMu_eq_literal (b : Block) (a d : Option (Fin 8)) :
    reconstructMu caseThree b a d =
      RationalCertificates.CaseThree.InterpolationWeights.literalMu b a d := by
  revert b a d
  decide +kernel

/-- Reconstruction agrees with the interpolation table at the upper endpoint of CaseThree. -/
theorem caseThree_reconstructMu_eq_upper_literal (b : Block) (a d : Option (Fin 8)) :
    reconstructMu caseThree b a d =
      RationalCertificates.CaseThree.Upper.MatrixBridge.literalMu b a d :=
  caseThree_reconstructMu_eq_literal b a d

/-- For the memory-eight rational ADMM certificate on `[187/100, 47/25]`, every
reconstructed interpolation weight is nonnegative in ℚ, in both blocks and
including weights indexed by the origin. -/
theorem caseThree_reconstructMu_nonneg (b : Block) (a d : Option (Fin 8)) :
    0 ≤ reconstructMu caseThree b a d := by
  rw [caseThree_reconstructMu_eq_literal]
  revert b a d
  decide +kernel

end ADMM.FiniteMemory.Reconstruction
