import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Sign
import Mathlib.Data.Sign.Basic

noncomputable section
open Matrix
open scoped InnerProductSpace ComplexOrder
namespace OptlibRecovery.LassoAlgebra
variable {n m : ℕ+} {A : Matrix (Fin m) (Fin n) ℝ}

lemma dot_mul_eq_transpose_mul_dot (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : u ⬝ᵥ A *ᵥ v = Aᵀ *ᵥ u ⬝ᵥ v := by
  rw [dotProduct_mulVec, mulVec_transpose]

lemma mulVec_sub (u v : Fin n → ℝ) : A *ᵥ u - A *ᵥ v = A *ᵥ (u - v) :=
  (Matrix.mulVec_sub A u v).symm

lemma norm2eq_dot (x : EuclideanSpace ℝ (Fin m)) : ‖x‖ ^ 2 = x ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

lemma real_inner_eq_dot (x y : EuclideanSpace ℝ (Fin m)) : ⟪x, y⟫_ℝ = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private lemma realSign_eq (x : ℝ) : Real.sign x = (SignType.sign x : ℝ) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx, sign_neg hx]
  · simp
  · simp [Real.sign_of_pos hx, sign_pos hx]

lemma real_sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rw [realSign_eq]
  exact sign_mul_abs x

lemma Transpose_mul_self_eq_zero {A : Matrix (Fin m) (Fin n) ℝ} :
    Aᵀ * A = 0 ↔ A = 0 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.conjTranspose_mul_self_eq_zero (A := A))
end OptlibRecovery.LassoAlgebra
