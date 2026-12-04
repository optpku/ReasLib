/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseFourLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperEndpointMatrixLookups
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import ReasLib.Data.Fin.Numerals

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
  cases b <;> fin_cases a <;> fin_cases d <;>
    norm_num [reconstructMu, lagCoefficient, Fin.sum_univ_succ]

/-- Every reconstructed interpolation weight for the memory-two rational ADMM certificate
is nonnegative in both blocks, including weights indexed by the origin. -/
theorem caseOne_reconstructMu_nonneg (b : Block) (a d : Option (Fin 2)) :
    0 ≤ reconstructMu caseOne b a d := by
  rw [caseOne_reconstructMu_eq_literal]
  cases b <;> fin_cases a <;> fin_cases d <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- For the memory-six rational ADMM certificate on `[17/10, 187/100]`, every reconstructed
interpolation weight equals its exact rational table entry. The equality holds in both blocks,
including diagonal entries and the origin on either axis. -/
theorem caseTwo_reconstructMu_eq_literal (b : Block) (a d : Option (Fin 6)) :
    reconstructMu caseTwo b a d =
      RationalCertificates.CaseTwo.Lower.MatrixBridge.literalMu b a d := by
  cases b <;> fin_cases a <;> fin_cases d <;>
    norm_num [reconstructMu, lagCoefficient, Fin.sum_univ_succ] <;>
    simp only [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_natCast] <;> norm_num

namespace RationalCertificates.CaseTwo.Lower.MatrixBridge

/-- For the memory-six rational ADMM certificate on `[17/10, 187/100]`, every reconstructed
interpolation weight is nonnegative in ℚ, including diagonal and origin entries in both blocks. -/
theorem mu_nonneg (b : Block) (a d : Option (Fin 6)) :
    0 ≤ reconstructMu caseTwo b a d := by
  rw [caseTwo_reconstructMu_eq_literal]
  cases b <;> fin_cases a <;> fin_cases d <;> norm_num

end RationalCertificates.CaseTwo.Lower.MatrixBridge

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- In each block, every reconstructed interpolation weight for the memory-eight rational
ADMM certificate equals its exact lower-endpoint candidate, including the origin and diagonal
entries. -/
theorem caseFour_reconstructMu_eq_literal (b : Block) (a d : Option (Fin 8)) :
    reconstructMu caseFour b a d =
      RationalCertificates.CaseFour.Lower.MatrixBridge.literalMu b a d := by
  cases b <;> fin_cases a <;> fin_cases d <;>
    norm_num [reconstructMu, lagCoefficient, Fin.sum_univ_succ] <;>
    simp only [Fin.le_iff_val_le_val] <;> norm_num

/-- Every reconstructed interpolation weight for the memory-eight rational ADMM certificate
is nonnegative in both blocks, including weights indexed by the origin. -/
theorem caseFour_reconstructMu_nonneg (b : Block) (a d : Option (Fin 8)) :
    0 ≤ reconstructMu caseFour b a d := by
  rw [caseFour_reconstructMu_eq_literal]
  cases b <;> fin_cases a <;> fin_cases d <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- For the memory-eight rational ADMM certificate on `[187/100, 47/25]`, every
reconstructed interpolation weight equals its exact upper-endpoint table entry.
The equality holds in both blocks, including origin and diagonal entries. -/
theorem caseThree_reconstructMu_eq_upper_literal (b : Block) (a d : Option (Fin 8)) :
    reconstructMu caseThree b a d =
      RationalCertificates.CaseThree.Upper.MatrixBridge.literalMu b a d := by
  cases b <;> fin_cases a <;> fin_cases d <;>
    norm_num [reconstructMu, lagCoefficient, Fin.sum_univ_succ] <;>
    simp only [Fin.le_iff_val_le_val] <;> norm_num

/-- For the memory-eight rational ADMM certificate on `[187/100, 47/25]`, every
reconstructed interpolation weight is nonnegative in ℚ, in both blocks and
including weights indexed by the origin. -/
theorem caseThree_reconstructMu_nonneg (b : Block) (a d : Option (Fin 8)) :
    0 ≤ reconstructMu caseThree b a d := by
  rw [caseThree_reconstructMu_eq_upper_literal]
  cases b <;> fin_cases a <;> fin_cases d <;> norm_num

end ADMM.FiniteMemory.Reconstruction
