/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Analysis.InverseProblems.SpectralFilter
import ReasLib.Analysis.InverseProblems.TSVD

/-!
# Vogel, Exercise 1.10

For a square orthogonal SVD with positive singular values, a Gramian source
witness satisfies `fTrue = (Kᵀ * K).toEuclideanLin w`. At positive cutoff `α`,
the TSVD error is bounded by `α * ‖w‖ + δ / Real.sqrt α`. For positive `δ`
and `‖w‖`, the a priori cutoff `Real.rpow (δ / ‖w‖) (2 / 3 : ℝ)` gives the
bound `2 * Real.rpow ‖w‖ (1 / 3 : ℝ) * Real.rpow δ (2 / 3 : ℝ)`.
-/

open scoped Matrix
open FilterRegularization SpectralFilter

universe u

/- The stronger Exercise 1.10 source condition is a special case of the
Chapter 1 `Kᵀ z` source condition from `Remark_1_2_1`, with canonical witness
`z = K.toEuclideanLin w`. -/
#check (_root_.Matrix.eq_transpose_apply_of_eq_gramian_apply :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (fTrue w : EuclideanSpace ℝ n)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w),
    fTrue = (Kᵀ).toEuclideanLin (K.toEuclideanLin w))

/- The squared Gramian-weighted TSVD residual is bounded by `α ^ 2` on each
singular component. -/
#check (_root_.SpectralFilter.tsvd_residual_sq_le :
  ∀ {α s : ℝ} (hα_pos : 0 < α) (_hs_pos : 0 < s),
    (((1 - SpectralFilter.tsvd α (s ^ 2)) * s ^ 2) ^ 2) ≤ α ^ 2)

/- An orthogonal matrix preserves the Euclidean norm
of the vector obtained from `Matrix.toEuclideanLin`. -/
#check (_root_.Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n),
    ‖Matrix.toEuclideanLin V x‖ ^ 2 = ‖x‖ ^ 2)

/- If a diagonal map has squared coefficients bounded by `α ^ 2`, its output
has squared norm at most `α ^ 2` times the input's squared norm. -/
#check (_root_.Matrix.toEuclideanLin_diagonal_norm_sq_le :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (c : n → ℝ) (x : EuclideanSpace ℝ n) {α : ℝ}
    (hbound : ∀ i, (c i) ^ 2 ≤ α ^ 2),
    ‖Matrix.toEuclideanLin (Matrix.diagonal c) x‖ ^ 2 ≤ α ^ 2 * ‖x‖ ^ 2)

/- Under the orthogonal SVD
`K = U * Matrix.diagonal s * Vᵀ`, the Gramian `Kᵀ * K` is
`V * Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ`. -/
#check (_root_.Matrix.transpose_mul_self_eq_svd_sq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ),
    Kᵀ * K = V * Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ)

/- Multiplying the TSVD reconstruction matrix by
`K` leaves the right-singular basis `V` and replaces the diagonal entries by
`SpectralFilter.tsvd α (s i ^ 2)`. -/
#check (_root_.FilterRegularization.tsvd_reconstructionMatrix_mul :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ) {α : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i),
    reconstructionMatrix U V s tsvd α * K =
      V * Matrix.diagonal (fun i ↦ SpectralFilter.tsvd α (s i ^ 2)) * Vᵀ)

/- Applying `Matrix.toEuclideanLin` twice is the
same as applying the product matrix once. -/
#check (_root_.Matrix.toEuclideanLin_mul_apply :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n),
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) =
      Matrix.toEuclideanLin (A * B) x)

/- The transpose of an orthogonal matrix followed by the original matrix
acts as the identity on `EuclideanSpace ℝ n`. -/
#check (_root_.Matrix.toEuclideanLin_apply_transpose_of_orthogonal :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n),
    Matrix.toEuclideanLin V (Matrix.toEuclideanLin Vᵀ x) = x)

/- The transpose of an orthogonal matrix cancels
the original matrix on `EuclideanSpace ℝ n`. -/
#check (_root_.Matrix.toEuclideanLin_transpose_apply_of_orthogonal :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n),
    Matrix.toEuclideanLin Vᵀ (Matrix.toEuclideanLin V x) = x)

/- The TSVD noise term satisfies the standard
`δ / Real.sqrt α` bound from the earlier Chapter 1 TSVD analysis. -/
#check (_root_.FilterRegularization.tsvd_noiseError_norm_le :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (η : EuclideanSpace ℝ n) {α δ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_pos : 0 < α)
    (h_noise : ‖η‖ ≤ δ),
    ‖noiseError (reconstruction U V s tsvd α) η‖ ≤
      δ / Real.sqrt α)

/- The Gramian source condition becomes a single
diagonal action after passing to `Vᵀ` coordinates. -/
#check (_root_.Matrix.toEuclideanLin_gramian_in_right_coordinates :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue w : EuclideanSpace ℝ n)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w),
    Matrix.toEuclideanLin Vᵀ fTrue =
      Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ s i ^ 2))
        (Matrix.toEuclideanLin Vᵀ w))

/- The stronger source condition puts the TSVD
truncation bias into one diagonal form in the right-singular basis. -/
#check (_root_.FilterRegularization.tsvd_gramian_truncationError_eq_diagonal :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue w : EuclideanSpace ℝ n) {α : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w),
    truncationError
        (reconstruction U V s tsvd α)
        (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
        fTrue =
      Matrix.toEuclideanLin V
        (Matrix.toEuclideanLin
          (Matrix.diagonal
            (fun i ↦ (SpectralFilter.tsvd α (s i ^ 2) - 1) * s i ^ 2))
          (Matrix.toEuclideanLin Vᵀ w)))

/- Under the squared source condition
`fTrue = (Kᵀ * K).toEuclideanLin w`, the TSVD truncation bias is bounded by
`α * ‖w‖`. -/
#check (_root_.FilterRegularization.tsvd_gramian_truncationError_norm_le :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue w : EuclideanSpace ℝ n) {α : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_pos : 0 < α)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w),
    ‖truncationError
        (reconstruction U V s tsvd α)
        (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
        fTrue‖ ≤
      α * ‖w‖)

/- In the square finite-dimensional TSVD/SVD setup used locally in Chapter 1,
the stronger source condition `fTrue = (Kᵀ * K).toEuclideanLin w` yields the
pre-optimization total-error bound with source exponent `1`. -/
#check (_root_.FilterRegularization.tsvd_gramian_error_norm_le :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue w d η : EuclideanSpace ℝ n) {α δ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_pos : 0 < α)
    (h_data : d = K.toEuclideanLin fTrue + η)
    (h_noise : ‖η‖ ≤ δ)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w),
    ‖reconstruction U V s tsvd α d - fTrue‖ ≤
      α * ‖w‖ + δ / Real.sqrt α)

/- For positive `δ` and positive source norm `sourceNorm`, evaluating the
TSVD objective `α * sourceNorm + δ / Real.sqrt α` at the a priori choice
`α = Real.rpow (δ / sourceNorm) (2 / 3 : ℝ)` gives the order-`δ^(2 / 3)`
bound used in the final Exercise 1.10 estimate. In the source-condition
application, one specializes to `sourceNorm = ‖w‖`. -/
#check (_root_.FilterRegularization.bias_add_noise_le_of_aPriori_cutoff :
  ∀ (sourceNorm : ℝ) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hSourceNorm_pos : 0 < sourceNorm),
    Real.rpow (δ / sourceNorm) (2 / 3 : ℝ) * sourceNorm +
        δ / Real.sqrt (Real.rpow (δ / sourceNorm) (2 / 3 : ℝ)) ≤
      2 * Real.rpow sourceNorm (1 / 3 : ℝ) * Real.rpow δ (2 / 3 : ℝ))

/- vogel | Chap01.Exercise_1_10 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Exercise_1_10
In the same square finite-dimensional TSVD/SVD setup,
if `fTrue` lies in `Range(Kᵀ * K)` through the explicit source witness
`fTrue = (Kᵀ * K).toEuclideanLin w`, then the a priori parameter choice
`α = Real.rpow (δ / ‖w‖) (2 / 3 : ℝ)` yields an order-`δ^(2 / 3)` TSVD
error bound. -/
#check (_root_.FilterRegularization.tsvd_gramian_error_norm_le_of_aPriori_cutoff :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue w d η : EuclideanSpace ℝ n) {δ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hδ_pos : 0 < δ)
    (hw_pos : 0 < ‖w‖)
    (h_data : d = K.toEuclideanLin fTrue + η)
    (h_noise : ‖η‖ ≤ δ)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w),
    ‖reconstruction U V s tsvd (Real.rpow (δ / ‖w‖) (2 / 3 : ℝ)) d - fTrue‖ ≤
      2 * Real.rpow ‖w‖ (1 / 3 : ℝ) * Real.rpow δ (2 / 3 : ℝ))
