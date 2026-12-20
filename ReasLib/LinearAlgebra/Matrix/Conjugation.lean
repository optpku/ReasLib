/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Trace, characteristic polynomial and adjugate under change of basis -/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {A B : Matrix n n R}

/-- Conjugation preserves the trace over a commutative semiring. -/
theorem trace_conj_of_mul_eq_one {S : Type*} [CommSemiring S] {U V M : Matrix n n S}
    (h : V * U = 1) : (U * M * V).trace = M.trace := by
  rw [trace_mul_cycle, h, one_mul]

/-- The trace pairing of rectangular matrices is invariant under simultaneous
orthogonal changes of the row and column coordinates. -/
theorem trace_transpose_mul_of_orthogonal {S m : Type*} [CommSemiring S] [Fintype m]
    [DecidableEq m] {U : Matrix m m S} {V : Matrix n n S}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (X Y : Matrix m n S) :
    ((U * X * Vᵀ)ᵀ * (U * Y * Vᵀ)).trace = (Xᵀ * Y).trace := by
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, ← Matrix.mul_assoc Xᵀ,
    ← Matrix.mul_assoc, trace_conj_of_mul_eq_one hV]

theorem charpoly_conj_of_mul_eq_one {S : Matrix n n R} (h : B * A = 1) :
    (A * S * B).charpoly = S.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- A right inverse determines the adjugate. -/
theorem adjugate_eq_det_smul_of_mul_eq_one (h : A * B = 1) :
    adjugate A = A.det • B := by
  calc
    adjugate A = adjugate A * (A * B) := by rw [h, mul_one]
    _ = A.det • B := by rw [← mul_assoc, adjugate_mul, smul_mul, one_mul]

/-- For a unit determinant, replace the adjugate by the inverse times the determinant. -/
theorem adjugate_eq_det_smul_inv (h : IsUnit A.det) : adjugate A = A.det • A⁻¹ :=
  adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv A h)

/-- Adjugation commutes with change of basis, including for singular matrices. -/
theorem adjugate_conj_of_mul_eq_one (h : A * B = 1) (M : Matrix n n R) :
    adjugate (A * M * B) = A * adjugate M * B := by
  have h' := mul_eq_one_comm.mp h
  rw [adjugate_mul_distrib, adjugate_mul_distrib,
    adjugate_eq_det_smul_of_mul_eq_one h, adjugate_eq_det_smul_of_mul_eq_one h',
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← det_mul, h', det_one, one_smul, mul_assoc]

end Matrix

end
