import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Corollary_5_13
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b07dca95e151a2bf059d574a














-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/- Corollary 5.13 is a `bridge/view` specialization of the Chapter 5 real-valued smoothness owner
predicate `is_l_smooth_on`, specialized to `Set.univ`, with Theorem 5.12 as its
`core/canonical` Hessian characterization. The source-facing content here is the Euclidean
coordinate realization in terms of the Hessian matrix of `bilinearIteratedFDerivTwo ℝ f x` and its
largest eigenvalue. -/

/-  The Hessian of a twice differentiable function on `ℝ^n`, written as a matrix in the standard
Euclidean basis. -/

def recovered_0 (f : E → ℝ) (x : E) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix₂ ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (bilinearIteratedFDerivTwo ℝ f x)

-- Proof sketch: `ContDiff ℝ 2 f` implies that the second derivative of `f` at every point is
-- symmetric via `ContDiffAt.isSymmSndFDerivAt`. Translating the resulting symmetric bilinear form
-- to the standard basis identifies `hessian_matrix f x` as a Hermitian real matrix.
/-  The Hessian matrix of a `C²` real-valued function on `ℝ^n` is Hermitian. -/

example : @recovered_0 = @_root_.hessian_matrix := rfl
#print axioms recovered_0

theorem recovered_1 (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    (hessian_matrix f x).IsHermitian := by
  first
  | exact _root_.hessian_matrix_isHermitian
  | exact _root_.hessian_matrix_isHermitian (f := f) (hf := hf) (x := x)
  | solve | apply _root_.hessian_matrix_isHermitian <;> assumption

#print axioms recovered_1

lemma recovered_2
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    iteratedDeriv 2 (fun t : ℝ ↦ f (AffineMap.lineMap (x - v) (x + v) t)) (1 / 2 : ℝ) =
      4 * bilinearIteratedFDerivTwo ℝ f x v v := by
  first
  | exact _root_.midpointPullbackSecondDeriv_eq_fourHessianQuadratic
  | exact _root_.midpointPullbackSecondDeriv_eq_fourHessianQuadratic (f := f) (hf := hf) (x := x) (v := v)
  | solve | apply _root_.midpointPullbackSecondDeriv_eq_fourHessianQuadratic <;> assumption

#print axioms recovered_2

lemma recovered_3
    {f : E → ℝ} (hconvex : ConvexOn ℝ Set.univ f) (hf : ContDiff ℝ 2 f) (x : E) :
    (bilinearIteratedFDerivTwo ℝ f x).IsPosSemidef := by
  first
  | exact _root_.hessianBilinear_isPosSemidef
  | exact _root_.hessianBilinear_isPosSemidef (f := f) (hconvex := hconvex) (hf := hf) (x := x)
  | solve | apply _root_.hessianBilinear_isPosSemidef <;> assumption

#print axioms recovered_3

lemma recovered_4
    {f : E → ℝ} (hconvex : ConvexOn ℝ Set.univ f) (hf : ContDiff ℝ 2 f) (x : E) :
    (hessian_matrix f x).PosSemidef := by
  first
  | exact _root_.hessianMatrix_posSemidef
  | exact _root_.hessianMatrix_posSemidef (f := f) (hconvex := hconvex) (hf := hf) (x := x)
  | solve | apply _root_.hessianMatrix_posSemidef <;> assumption

#print axioms recovered_4

lemma recovered_5
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessian_matrix f x) =
      InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ f) x) := by
  first
  | exact _root_.hessianMatrix_toEuclideanCLM_eq_continuousLinearMapOfHessian
  | exact _root_.hessianMatrix_toEuclideanCLM_eq_continuousLinearMapOfHessian (f := f) (hf := hf) (x := x)
  | solve | apply _root_.hessianMatrix_toEuclideanCLM_eq_continuousLinearMapOfHessian <;> assumption

#print axioms recovered_5

lemma recovered_6
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖₊ = ‖hessian_matrix f x‖₊ := by
  first
  | exact _root_.hessianOperatorNNNorm_eq_hessianMatrixNNNorm
  | exact _root_.hessianOperatorNNNorm_eq_hessianMatrixNNNorm (f := f) (hf := hf) (x := x)
  | solve | apply _root_.hessianOperatorNNNorm_eq_hessianMatrixNNNorm <;> assumption

#print axioms recovered_6

lemma recovered_7
    {A : Matrix (Fin n) (Fin n) ℝ} {L : NNReal} (hn : 0 < n) (hAherm : A.IsHermitian)
    (hApos : A.PosSemidef) :
    ‖A‖₊ ≤ L ↔ hAherm.eigenvalues₀ ⟨0, by simpa using hn⟩ ≤ (L : ℝ) := by
  first
  | exact _root_.hessianMatrix_nnnorm_le_iff_topEigenvalue_le
  | exact _root_.hessianMatrix_nnnorm_le_iff_topEigenvalue_le (A := A) (L := L) (hn := hn) (hAherm := hAherm) (hApos := hApos)
  | solve | apply _root_.hessianMatrix_nnnorm_le_iff_topEigenvalue_le <;> assumption

#print axioms recovered_7

theorem recovered_8
    {f : E → ℝ} {L : NNReal} (hn : 0 < n) (hconvex : ConvexOn ℝ Set.univ f)
    (hf : ContDiff ℝ 2 f) :
    is_l_smooth_on f Set.univ L ↔
      ∀ x : E, (hessian_matrix_isHermitian f hf x).eigenvalues₀ ⟨0, by simpa using hn⟩ ≤
        (L : ℝ) := by
  first
  | exact _root_.convex_is_l_smooth_iff_hessian_max_eigenvalue_le
  | exact _root_.convex_is_l_smooth_iff_hessian_max_eigenvalue_le (f := f) (L := L) (hn := hn) (hconvex := hconvex) (hf := hf)
  | solve | apply _root_.convex_is_l_smooth_iff_hessian_max_eigenvalue_le <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_b07dca95e151a2bf059d574a
