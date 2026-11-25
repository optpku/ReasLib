module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
import Mathlib.Tactic.FinCases

public section

namespace ADMM.FiniteMemory.Reconstruction

open MatrixAssembly
open RationalCertificates.CaseOne.Upper.MatrixBridge

/-- For each block, optional interpolation coordinate, and paired history coordinate, the
memory-two upper moment table equals the finite sum of position differences weighted by the
literal rational interpolation weights. -/
theorem caseOneUpper_interpolationMoment_eq_literal
    (b : Block) (d : Option (Fin 2)) (i : Fin 3 × Fin 2) :
    interpolationMoment literalMu b d i = literalMoment b d i := by
  rcases i with ⟨i, a⟩
  cases b <;> fin_cases d <;> fin_cases i <;> fin_cases a <;>
    simp only [interpolationMoment, Fintype.sum_option, Fin.sum_univ_two,
      interpolationPosition, unitVector_apply] <;> decide +kernel

end ADMM.FiniteMemory.Reconstruction
