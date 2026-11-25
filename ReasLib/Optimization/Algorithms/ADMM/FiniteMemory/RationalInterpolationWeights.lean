module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrixEntries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import ReasLib.Data.Fin.Numerals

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

end ADMM.FiniteMemory.Reconstruction
