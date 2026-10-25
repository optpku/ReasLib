import ReasLib.Analysis.Calculus.LeastSquares
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Mul
import experiment.«optlib-merge».tests.LassoAlgebraRecovery

noncomputable section
open Matrix Set
open scoped InnerProductSpace
namespace OptlibRecovery.LassoAnalysis
variable {n m : ℕ+} {b : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}

private lemma matrix_adjoint (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    A.toEuclideanLin.toContinuousLinearMap.adjoint u = WithLp.toLp 2 (Aᵀ *ᵥ u) := by
  rw [← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toLpLin_apply]

lemma quadratic_gradient : ∀ x : EuclideanSpace ℝ (Fin n),
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin n) => (A *ᵥ x) ⬝ᵥ (A *ᵥ x))
      (WithLp.toLp 2 ((2 : ℝ) • (Aᵀ *ᵥ (A *ᵥ x)))) x := by
  intro x
  have h := A.toEuclideanLin.toContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq
    1 (0 : EuclideanSpace ℝ (Fin m)) x
  simp only [mul_one, sub_zero, one_mul, matrix_adjoint] at h
  convert h using 1
  · funext u
    exact (OptlibRecovery.LassoAlgebra.norm2eq_dot
      (m:=m) (WithLp.toLp 2 (A *ᵥ u))).symm

-- Preserve the original private auxiliary visibility.
private lemma linear_gradient : ∀ x : EuclideanSpace ℝ (Fin n),
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin n) => b ⬝ᵥ (A *ᵥ x))
      (WithLp.toLp 2 (Aᵀ *ᵥ b)) x := by
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((innerSL ℝ (WithLp.toLp 2 b)).comp A.toEuclideanLin.toContinuousLinearMap).hasFDerivAt (x:=x)
  rw [ContinuousLinearMap.innerSL_apply_comp, matrix_adjoint] at h
  convert h using 1
  funext u
  simp [EuclideanSpace.inner_eq_star_dotProduct]
  exact (OptlibRecovery.LassoAlgebra.dot_mul_eq_transpose_mul_dot
    (A:=A) (WithLp.toLp 2 b) u).trans (dotProduct_comm _ _)

lemma affine_sq_gradient : ∀ x : EuclideanSpace ℝ (Fin n),
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin n) =>
      (1/2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x-b)‖ ^ 2)
      (WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x-b))) x := by
  intro x
  have h := A.toEuclideanLin.toContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq
    (1/2) (WithLp.toLp 2 b) x
  norm_num only [mul_one_div_cancel, one_smul] at h
  simpa only [matrix_adjoint] using h

lemma affine_sq_convex : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin n) =>
    (1/2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x-b)‖ ^ 2) := by
  have hc := ((convexOn_dist (WithLp.toLp 2 b) (convex_univ (𝕜:=ℝ))).pow
    (fun _ _ => dist_nonneg) 2).smul (show (0:ℝ) ≤ 1/2 by norm_num)
  simpa [Function.comp_def, dist_eq_norm, smul_eq_mul] using
    hc.comp_linearMap A.toEuclideanLin

lemma norm_one_convex : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin n) =>
    ∑ i : Fin n, ‖x i‖) := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] PiLp 1 (fun _ : Fin n => ℝ) :=
    (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  have hc := (convexOn_univ_norm (E:=PiLp 1 (fun _ : Fin n => ℝ))).comp_linearMap T
  simpa [Function.comp_def, PiLp.norm_eq_of_L1, T] using hc
end OptlibRecovery.LassoAnalysis
