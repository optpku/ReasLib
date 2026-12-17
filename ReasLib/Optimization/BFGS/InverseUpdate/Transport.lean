/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.BFGS.InverseUpdate

/-!
# Change of variables for inverse BFGS

Push the step forward and pull the gradient difference back. The inverse
update then commutes with congruence by a rectangular matrix. For nonzero
curvature a rank-one change of the coordinate matrix in the step direction
also has no effect on the projected part of the update.

These identities give the change of variables in the collinear scaling
algorithm of Sun and Yuan, *Optimization Theory and Methods*, §6.2.4.
-/

public section

open Matrix

namespace BFGS

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Congruence of the inverse update under a linear change of coordinates.
Neither invertibility nor a nonzero pairing is needed. -/
theorem inverseUpdate_congruence
    (H : Matrix ι ι ℝ) (U : Matrix κ ι ℝ)
    (v r : EuclideanSpace ℝ ι) (s y : EuclideanSpace ℝ κ)
    (hv : U *ᵥ v = s.ofLp) (hr : y ᵥ* U = r.ofLp) :
    U * inverseUpdate H r v * Uᵀ = inverseUpdate (U * H * Uᵀ) y s := by
  have ht : dotProduct v r = dotProduct s y := by
    rw [dotProduct_comm, ← hr, ← dotProduct_mulVec, hv, dotProduct_comm]
  let a := (dotProduct s y)⁻¹
  have hl : U * (1 - a • vecMulVec v r) = (1 - a • vecMulVec s y) * U := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, hv, hr]
  have hu : (1 - a • vecMulVec r v) * Uᵀ = Uᵀ * (1 - a • vecMulVec y s) := by
    simpa only [transpose_mul, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
      using congrArg Matrix.transpose hl
  rw [inverseUpdate_eq_compactForm, inverseUpdate_eq_compactForm, ht, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose, hv]
  congr 1
  rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hl]
  simp only [Matrix.mul_assoc]
  rw [hu]

omit [DecidableEq ι] in
/-- A rank-one change to the coordinate matrix along the new step is
annihilated by the left factor of the compact BFGS formula. -/
theorem inverseUpdate_sub_rankOne
    (H : Matrix ι ι ℝ) (J : Matrix κ ι ℝ) (h : ι → ℝ)
    (s y : EuclideanSpace ℝ κ) (hsy : dotProduct s y ≠ 0) :
    inverseUpdate ((J - vecMulVec s h) * H * (J - vecMulVec s h)ᵀ) y s =
      inverseUpdate (J * H * Jᵀ) y s := by
  let P := (1 : Matrix κ κ ℝ) - (dotProduct s y)⁻¹ • vecMulVec s y
  have hs : P *ᵥ s = 0 := by
    dsimp only [P]
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_comm y.ofLp]
    ext i
    change s i - (dotProduct s y)⁻¹ * (s i * dotProduct s y) = 0
    rw [mul_comm (s i), inv_mul_cancel_left₀ hsy, sub_self]
  have hl : P * (J - vecMulVec s h) = P * J := by
    rw [Matrix.mul_sub, mul_vecMulVec, hs, zero_vecMulVec, sub_zero]
  have hu : (J - vecMulVec s h)ᵀ * Pᵀ = Jᵀ * Pᵀ := by
    rw [← transpose_mul, ← transpose_mul, hl]
  rw [inverseUpdate_eq_compactForm, inverseUpdate_eq_compactForm]
  have he : 1 - (dotProduct s y)⁻¹ • vecMulVec y s = Pᵀ := by
    dsimp only [P]
    rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hl]
  simp only [Matrix.mul_assoc, hu, P]

/-- Collinear scaling in transformed coordinates, allowing rectangular
coordinate matrices and nonsymmetric inverse approximations. -/
theorem inverseUpdate_collinearScaling
    (H : Matrix ι ι ℝ) (J : Matrix κ ι ℝ) (h : ι → ℝ) (γ : ℝ)
    (v r : EuclideanSpace ℝ ι) (s y : EuclideanSpace ℝ κ)
    (hv : (J - vecMulVec s h) *ᵥ v = s.ofLp)
    (hr : y ᵥ* (J - vecMulVec s h) = r.ofLp)
    (hsy : dotProduct s y ≠ 0) :
    let J' := γ • (J - vecMulVec s h)
    J' * inverseUpdate H r v * J'ᵀ = γ ^ 2 • inverseUpdate (J * H * Jᵀ) y s := by
  dsimp only
  rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq,
    inverseUpdate_congruence H _ v r s y hv hr, inverseUpdate_sub_rankOne H J h s y hsy]

end BFGS
