/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods,
Nonlinear Programming, §5.4.7.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace and determinant of a scaled rank one correction

The trace is measured after an arbitrary fixed congruence. The determinant
inequality follows by reducing the correction to a one by one matrix.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem PosDef.det_le_det_add_smul_vecMulVec {B : Matrix n n ℝ} (hb : B.PosDef)
    (x : n → ℝ) {θ : ℝ} (ht : 0 ≤ θ) :
    B.det ≤ (B + θ • vecMulVec x x).det := by
  have he : θ • vecMulVec x x = replicateCol Unit (θ • x) * replicateRow Unit x := by
    ext i j
    simp [Matrix.mul_apply, mul_assoc, vecMulVec]
  rw [he, det_add_replicateCol_mul_replicateRow
    (isUnit_iff_ne_zero.mpr hb.det_pos.ne'), det_unique (n := Unit)]
  have hn : 0 ≤ x ⬝ᵥ B⁻¹ *ᵥ x := by
    simpa using hb.inv.posSemidef.dotProduct_mulVec_nonneg x
  have hs : (replicateRow Unit x * B⁻¹ * replicateCol Unit (θ • x)) default default =
      θ * (x ⬝ᵥ B⁻¹ *ᵥ x) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [replicateRow_apply, Matrix.mul_apply, replicateCol_apply,
      Pi.smul_apply, smul_eq_mul, dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    ring
  rw [Matrix.add_apply, hs, Matrix.one_apply_eq]
  exact le_mul_of_one_le_right hb.det_pos.le (le_add_of_nonneg_right (mul_nonneg ht hn))

theorem trace_congruence_smul_vecMulVec (T : Matrix n n ℝ) (x : EuclideanSpace ℝ n) (a : ℝ) :
    (T * (a • vecMulVec x x) * Tᵀ).trace = a * ‖T.toEuclideanLin x‖ ^ 2 := by
  rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose, trace_vecMulVec, smul_eq_mul,
    ← real_inner_self_eq_norm_sq]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toEuclideanLin_apply]

theorem PosDef.congruence_real {B T : Matrix n n ℝ}
    (hb : B.PosDef) (ht : IsUnit T) : (T * B * Tᵀ).PosDef := by
  simpa using hb.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit ht)

end Matrix
