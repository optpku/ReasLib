/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! # The three-dimensional adjugate as a trace polynomial -/

public section

namespace Matrix

variable {K : Type*} [Field K] [CharZero K]

/-- The second elementary symmetric function of the eigenvalues expressed
through the first two power sums. No splitting field is needed. -/
@[expose] noncomputable def secondElementarySymmetric {ι : Type*} [Fintype ι]
    (A : Matrix ι ι K) : K :=
  (A.trace ^ 2 - (A * A).trace) / 2

theorem adjugate_fin_three_eq_sq_sub_trace_smul_add_secondElementarySymmetric
    (A : Matrix (Fin 3) (Fin 3) K) :
    A.adjugate = A * A - A.trace • A + A.secondElementarySymmetric • 1 := by
  rw [adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secondElementarySymmetric, trace, diag, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem trace_adjugate_fin_three (A : Matrix (Fin 3) (Fin 3) K) :
    A.adjugate.trace = A.secondElementarySymmetric := by
  rw [adjugate_fin_three_eq_sq_sub_trace_smul_add_secondElementarySymmetric,
    trace_add, trace_sub, trace_smul, trace_smul, trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat, secondElementarySymmetric]
  ring

end Matrix

end
