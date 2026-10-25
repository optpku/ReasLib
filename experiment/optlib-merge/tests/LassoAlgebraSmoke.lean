import ReasLib
import experiment.«optlib-merge».tests.LassoAlgebraRecovery
noncomputable section
open Matrix OptlibRecovery.LassoAlgebra
open scoped InnerProductSpace ComplexOrder

-- Distinct row/column dimensions: a square-only transpose theorem is insufficient.
example (A : Matrix (Fin 2) (Fin 3) ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 3)) : u ⬝ᵥ A *ᵥ v = Aᵀ *ᵥ u ⬝ᵥ v :=
  dot_mul_eq_transpose_mul_dot (m:=2) (n:=3) u v
example (A : Matrix (Fin 2) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    A *ᵥ x - A *ᵥ y = A *ᵥ (x-y) := OptlibRecovery.LassoAlgebra.mulVec_sub (m:=2) (n:=3) x y
example (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = x ⬝ᵥ x := norm2eq_dot (m:=3) x
example (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x,y⟫_ℝ = x ⬝ᵥ y := real_inner_eq_dot (m:=2) x y
example : Real.sign (-2) * |(-2 : ℝ)| = -2 := real_sign_mul_abs (-2)
example : Real.sign 0 * |(0 : ℝ)| = 0 := real_sign_mul_abs 0
example : Real.sign 2 * |(2 : ℝ)| = 2 := real_sign_mul_abs 2
example (A : Matrix (Fin 2) (Fin 3) ℝ) : Aᵀ * A = 0 ↔ A = 0 :=
  Transpose_mul_self_eq_zero (m:=2) (n:=3)
-- Existing canonical interface remains usable with empty coordinates as well.
example (A : Matrix (Fin 0) (Fin 3) ℝ) : Aᵀ * A = 0 ↔ A = 0 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.conjTranspose_mul_self_eq_zero (A:=A))
-- The quadratic residual identity needed by the later LASSO gradient/convexity proof.
example {m n : ℕ+} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ (x-y))),x-y⟫_ℝ =
      ‖WithLp.toLp 2 (A *ᵥ (x-y))‖ ^ 2 := by
  rw [real_inner_eq_dot, ← dot_mul_eq_transpose_mul_dot]
  exact (norm2eq_dot (m:=m) (WithLp.toLp 2 (A *ᵥ (x-y)))).symm
