/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Diagonal

public import ReasLib.Analysis.InverseProblems.RegularizationError
public import ReasLib.Analysis.InverseProblems.SpectralFilter
public import ReasLib.Analysis.Matrix.EuclideanAction
public import ReasLib.Analysis.SpecialFunctions.Pow
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional spectral reconstruction

A spectral reconstruction matrix acts in singular-vector coordinates with
diagonal entries `w α (sᵢ²) / sᵢ`. For a square singular value decomposition
with positive singular values, the bias is diagonal in the right singular
coordinates with coefficients `w α (sᵢ²) - 1`. For TSVD and Tikhonov, the
bias vanishes as the parameter decreases to zero, and data noise bounded by
`δ` contributes at most `δ / √α`. This yields convergence to the true
input under the parameter rule `α = δᵖ` for `0 < p < 2`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 1.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace FilterRegularization

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The square finite-dimensional spectral-filter reconstruction matrix for factors `U` and `V`,
singular-value data `s`, filter `w`, and parameter `α`. When `U` and `V` are orthogonal SVD
factors, the diagonal entries `w α (s i ^ 2) / s i` weight the singular directions. -/
@[expose]
def reconstructionMatrix (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ) :
    Matrix n n ℝ :=
  V * Matrix.diagonal (fun i ↦ w α (s i ^ 2) / s i) * Uᵀ

/-- The spectral-filter reconstruction matrix is the product of `V`, the diagonal matrix with
entries `w α (s i ^ 2) / s i`, and the transpose of `U`. -/
theorem reconstructionMatrix_def
    (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ) :
    reconstructionMatrix U V s w α =
      V * Matrix.diagonal (fun i ↦ w α (s i ^ 2) / s i) * Uᵀ := by
  unfold reconstructionMatrix
  rfl

/-- The square finite-dimensional spectral-filter reconstruction operator on `EuclideanSpace`
is the continuous linear endomorphism induced by `reconstructionMatrix U V s w α`. -/
@[expose]
def reconstruction (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin (reconstructionMatrix U V s w α)

/-- Applying the spectral-filter reconstruction to a datum `d` agrees with the action of
`reconstructionMatrix U V s w α` on `d` through `Matrix.toEuclideanLin`. -/
theorem reconstruction_apply
    (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ)
    (d : EuclideanSpace ℝ n) :
    reconstruction U V s w α d = Matrix.toEuclideanLin (reconstructionMatrix U V s w α) d := by
  unfold reconstruction
  rfl

/-- For any square real factors `U` and `V` and diagonal data `s`, the explicit SVD inverse
matrix `V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ` is the constant-one spectral-filter
reconstruction matrix at parameter zero. -/
theorem svdInverseMatrix_eq_reconstructionMatrix
    (U V : Matrix n n ℝ) (s : n → ℝ) :
    V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ =
      reconstructionMatrix U V s (fun _ _ ↦ (1 : ℝ)) 0 := by
  simp only [reconstructionMatrix_def, one_div]

/-- If `K = U * Matrix.diagonal s * Vᵀ` has orthogonal factors and strictly positive
singular values, applying its explicit SVD inverse to noisy data
`d = Matrix.toEuclideanLin K fTrue + η` gives the true signal plus the noise acted on
successively by `Uᵀ`, the reciprocal singular-value diagonal, and `V`. -/
theorem svdInverse_apply_eq_true_add_noise
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue d η : EuclideanSpace ℝ n)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (h_data : d = Matrix.toEuclideanLin K fTrue + η) :
    Matrix.toEuclideanLin
        (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) d =
      fTrue +
        Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin
            (Matrix.diagonal (fun i ↦ (s i)⁻¹))
            (Matrix.toEuclideanLin Uᵀ η)) := by
  have hUtU : Uᵀ * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).1 hU
  have hVVt : V * Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff n ℝ).1 hV
  have hDiagInv :
      Matrix.diagonal (fun i ↦ (s i)⁻¹) * Matrix.diagonal s = 1 := by
    have hCancel (i : n) : (s i)⁻¹ * s i = 1 := by simp [(hs_pos i).ne']
    rw [Matrix.diagonal_mul_diagonal]
    simp [hCancel]
  have hInverseMul :
      (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) * K = 1 := by
    calc
      (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) * K
          = (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) *
              (U * Matrix.diagonal s * Vᵀ) := by rw [hK]
      _ =
          V *
            (Matrix.diagonal (fun i ↦ (s i)⁻¹) * (Uᵀ * U) * Matrix.diagonal s) *
            Vᵀ := by simp [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Matrix.diagonal s) * Vᵀ := by
            rw [hUtU]
            simp [Matrix.mul_assoc]
      _ = V * 1 * Vᵀ := by rw [hDiagInv]
      _ = 1 := by simp [hVVt]
  have hSignal :
      Matrix.toEuclideanLin
          (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ)
          (Matrix.toEuclideanLin K fTrue) =
        fTrue := by
    calc
      Matrix.toEuclideanLin
          (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ)
          (Matrix.toEuclideanLin K fTrue)
          =
        Matrix.toEuclideanLin
          ((V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) * K) fTrue := by
            rw [Matrix.toEuclideanLin_mul_apply]
      _ = fTrue := by
            rw [hInverseMul]
            simp [Matrix.toEuclideanLin]
  have hNoise :
      Matrix.toEuclideanLin (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) η =
        Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin
            (Matrix.diagonal (fun i ↦ (s i)⁻¹))
            (Matrix.toEuclideanLin Uᵀ η)) := by
    calc
      Matrix.toEuclideanLin (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) η
          = Matrix.toEuclideanLin
              (V * (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ)) η := by
                simp [Matrix.mul_assoc]
      _ = Matrix.toEuclideanLin V
            (Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) η) := by
              rw [(Matrix.toEuclideanLin_mul_apply V
                (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) η).symm]
      _ = Matrix.toEuclideanLin V
            (Matrix.toEuclideanLin
              (Matrix.diagonal (fun i ↦ (s i)⁻¹))
              (Matrix.toEuclideanLin Uᵀ η)) := by
              congr 1
              rw [Matrix.toEuclideanLin_mul_apply]
  calc
    Matrix.toEuclideanLin (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) d
        =
      Matrix.toEuclideanLin (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ)
        (Matrix.toEuclideanLin K fTrue + η) := by
          rw [h_data]
    _ =
      Matrix.toEuclideanLin
          (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ)
          (Matrix.toEuclideanLin K fTrue) +
        Matrix.toEuclideanLin (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) η := by
          rw [map_add]
    _ = fTrue + Matrix.toEuclideanLin (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) η := by
          rw [hSignal]
    _ =
      fTrue +
        Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin
            (Matrix.diagonal (fun i ↦ (s i)⁻¹))
            (Matrix.toEuclideanLin Uᵀ η)) := by
              rw [hNoise]

/-- For a square real SVD with orthogonal factors and positive singular values,
the truncation error of an arbitrary spectral filter acts diagonally in the right
singular-vector coordinates with entries `w α (s i ^ 2) - 1`. -/
theorem truncationError_eq_diagonal_bias
    (K U V : Matrix n n ℝ) (s : n → ℝ) (fTrue : EuclideanSpace ℝ n)
    (w : ℝ → ℝ → ℝ) (α : ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i) :
    truncationError
        (reconstruction U V s w α)
        (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
        fTrue =
      Matrix.toEuclideanLin V
        (Matrix.toEuclideanLin
          (Matrix.diagonal (fun i ↦ w α (s i ^ 2) - 1))
          (Matrix.toEuclideanLin Vᵀ fTrue)) := by
  let dFilter : n → ℝ := fun i ↦ w α (s i ^ 2) / s i
  let dWeight : n → ℝ := fun i ↦ w α (s i ^ 2)
  let y : EuclideanSpace ℝ n := Matrix.toEuclideanLin Vᵀ fTrue
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).1 hU
  have hDiagMul : Matrix.diagonal dFilter * Matrix.diagonal s = Matrix.diagonal dWeight := by
    have hCancel (i : n) : dFilter i * s i = dWeight i := by
      exact div_mul_cancel₀ _ (hs_pos i).ne'
    rw [Matrix.diagonal_mul_diagonal]
    simp only [hCancel]
  have hMatrix : reconstructionMatrix U V s w α * K =
      V * Matrix.diagonal dWeight * Vᵀ := by
    calc
      reconstructionMatrix U V s w α * K =
          (V * Matrix.diagonal dFilter * Uᵀ) * (U * Matrix.diagonal s * Vᵀ) := by
        rw [reconstructionMatrix_def, hK]
      _ = V * (Matrix.diagonal dFilter * (Uᵀ * U) * Matrix.diagonal s) * Vᵀ := by
        simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal dFilter * Matrix.diagonal s) * Vᵀ := by
        rw [hUtU, Matrix.mul_one]
      _ = V * Matrix.diagonal dWeight * Vᵀ := by rw [hDiagMul]
  have hSignal : Matrix.toEuclideanLin V y = fTrue :=
    Matrix.toEuclideanLin_apply_transpose_of_orthogonal V hV fTrue
  rw [truncationError_eq, _root_.sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]
  change reconstruction U V s w α (Matrix.toEuclideanLin K fTrue) - fTrue = _
  rw [reconstruction_apply, Matrix.toEuclideanLin_mul_apply, hMatrix]
  rw [← Matrix.toEuclideanLin_mul_apply, ← Matrix.toEuclideanLin_mul_apply]
  change Matrix.toEuclideanLin V (Matrix.toEuclideanLin (Matrix.diagonal dWeight) y) - fTrue = _
  calc
    _ = Matrix.toEuclideanLin V (Matrix.toEuclideanLin (Matrix.diagonal dWeight) y) -
        Matrix.toEuclideanLin V y := by rw [hSignal]
    _ = Matrix.toEuclideanLin V (Matrix.toEuclideanLin (Matrix.diagonal dWeight) y - y) :=
      (map_sub _ _ _).symm
    _ = _ := by
      congr 1
      ext i
      simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        PiLp.toLp_apply, Matrix.mulVec_diagonal, dWeight]
      change w α (s i ^ 2) * y i - y i = (w α (s i ^ 2) - 1) * y i
      ring

/-- For a square real SVD with orthogonal factors and positive singular values,
the truncation error of TSVD or Tikhonov reconstruction tends to zero as the
regularization parameter tends to zero from above. -/
theorem tendsto_truncationError
    (K U V : Matrix n n ℝ) (s : n → ℝ) (fTrue : EuclideanSpace ℝ n)
    (w : ℝ → ℝ → ℝ)
    (h_filter : w = SpectralFilter.tsvd ∨ w = SpectralFilter.tikhonov)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i) :
    Tendsto
      (fun α : ℝ ↦
        truncationError
          (reconstruction U V s w α)
          (LinearMap.toContinuousLinearMap <|
            Matrix.toEuclideanLin K)
          fTrue)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (0 : EuclideanSpace ℝ n)) := by
  let y : EuclideanSpace ℝ n := Matrix.toEuclideanLin Vᵀ fTrue
  have hInnerCoord :
      Tendsto
        (fun α : ℝ ↦ fun i : n ↦ (w α (s i ^ 2) - 1) * y i)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (0 : n → ℝ)) := by
    -- Each coordinate of the diagonal bias tends to zero by the scalar filter limit.
    refine tendsto_pi_nhds.2 ?_
    intro i
    have hCoeff :
        Tendsto
          (fun α : ℝ ↦ w α (s i ^ 2) - 1)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (𝓝 (0 : ℝ)) :=
      SpectralFilter.tendsto_sub_one_of_eq_tsvd_or_tikhonov (hs_pos i) h_filter
    simpa using hCoeff.mul tendsto_const_nhds
  have hToLp :
      Tendsto
        (WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n)
        (𝓝 (0 : n → ℝ))
        (𝓝 (WithLp.toLp 2 (0 : n → ℝ))) := by
    have hToLpCont : Continuous (WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n) := by
      exact PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)
    exact hToLpCont.continuousAt.tendsto
  have hInner :
      Tendsto
        (fun α : ℝ ↦
          Matrix.toEuclideanLin
            (Matrix.diagonal (fun i ↦ w α (s i ^ 2) - 1))
            y)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (0 : EuclideanSpace ℝ n)) := by
    have hInnerToLp :
        Tendsto
          (fun α : ℝ ↦ WithLp.toLp 2 (fun i : n ↦ (w α (s i ^ 2) - 1) * y i))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (𝓝 (0 : EuclideanSpace ℝ n)) := by
      change
        Tendsto
          (((WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n) ∘
            fun α : ℝ ↦ fun i : n ↦ (w α (s i ^ 2) - 1) * y i))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (𝓝 (0 : EuclideanSpace ℝ n))
      simpa [WithLp.toLp_zero] using hToLp.comp hInnerCoord
    refine hInnerToLp.congr' ?_
    exact Eventually.of_forall fun α ↦ by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply,
        Matrix.mulVec_diagonal]
  have hOuter :
      Tendsto
        (fun z : EuclideanSpace ℝ n ↦ Matrix.toEuclideanLin V z)
        (𝓝 (0 : EuclideanSpace ℝ n))
        (𝓝 (0 : EuclideanSpace ℝ n)) := by
    -- The outer orthogonal change of basis is continuous.
    simpa using
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin V)).continuous.tendsto
        (0 : EuclideanSpace ℝ n)
  refine Tendsto.congr' ?_ (hOuter.comp hInner)
  exact Eventually.of_forall fun α ↦ by
    simpa [y] using
      (truncationError_eq_diagonal_bias K U V s fTrue w α hU hV hK hs_pos).symm

/-- For orthogonal factors, positive singular values, and positive `α`, TSVD or
Tikhonov reconstruction propagates a perturbation of norm at most `δ` to a
noise error of norm at most `δ / √α`. -/
theorem norm_noiseError_le
    (U V : Matrix n n ℝ) (s : n → ℝ) (η : EuclideanSpace ℝ n)
    (w : ℝ → ℝ → ℝ) {α δ : ℝ}
    (h_filter : w = SpectralFilter.tsvd ∨ w = SpectralFilter.tikhonov)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_pos : 0 < α)
    (h_noise : ‖η‖ ≤ δ) :
    ‖noiseError (reconstruction U V s w α) η‖ ≤
      δ / Real.sqrt α := by
  let coeff : n → ℝ := fun i ↦ w α (s i ^ 2) / s i
  let u : EuclideanSpace ℝ n := Matrix.toEuclideanLin Uᵀ η
  have hU_t : Uᵀ ∈ Matrix.orthogonalGroup n ℝ :=
    Matrix.transpose_mem_orthogonalGroup U hU
  have hCoeff_nonneg : ∀ i, 0 ≤ coeff i := by
    intro i
    rcases h_filter with rfl | rfl
    · -- The TSVD coefficients are either `1 / s i` or `0`.
      by_cases hcut : α ≤ s i ^ 2
      · simp [coeff, SpectralFilter.tsvd, hcut, (hs_pos i).le]
      · simp [coeff, SpectralFilter.tsvd, hcut]
    · -- The Tikhonov coefficients are positive because all factors are positive.
      change 0 ≤ SpectralFilter.tikhonov α (s i ^ 2) / s i
      rw [SpectralFilter.tikhonovAtSquare_div_eq_ratio (hs_pos i).ne']
      exact div_nonneg (hs_pos i).le (by positivity)
  have hCore :
      noiseError (reconstruction U V s w α) η =
        Matrix.toEuclideanLin V (Matrix.toEuclideanLin (Matrix.diagonal coeff) u) := by
    -- Rewrite the propagated noise into orthogonal-diagonal coordinates.
    rw [FilterRegularization.noiseError_eq, FilterRegularization.reconstruction_apply,
      FilterRegularization.reconstructionMatrix_def]
    rw [← Matrix.toEuclideanLin_mul_apply, ← Matrix.toEuclideanLin_mul_apply]
  have hDiag :
      ‖Matrix.toEuclideanLin (Matrix.diagonal coeff) u‖ ≤ (1 / Real.sqrt α) * ‖u‖ := by
    refine Matrix.toEuclideanLin_diagonal_norm_le coeff (1 / Real.sqrt α) u (by positivity) ?_
    intro i
    rw [abs_of_nonneg (hCoeff_nonneg i)]
    exact
      SpectralFilter.inverseBound_of_eq_tsvd_or_tikhonov h_filter hα_pos (hs_pos i)
  -- Remove the orthogonal factors and apply the diagonal coefficient bound.
  calc
    ‖noiseError (reconstruction U V s w α) η‖
      = ‖Matrix.toEuclideanLin V (Matrix.toEuclideanLin (Matrix.diagonal coeff) u)‖ := by
          rw [hCore]
    _ = ‖Matrix.toEuclideanLin (Matrix.diagonal coeff) u‖ := by
          rw [Matrix.toEuclideanLin_norm_eq_of_orthogonal V hV]
    _ ≤ (1 / Real.sqrt α) * ‖u‖ := hDiag
    _ = (1 / Real.sqrt α) * ‖η‖ := by
          congr 1
          simp [u, Matrix.toEuclideanLin_norm_eq_of_orthogonal Uᵀ hU_t]
    _ ≤ (1 / Real.sqrt α) * δ := by
          gcongr
    _ = δ / Real.sqrt α := by ring

/-- For a square real SVD with orthogonal factors and positive singular values,
TSVD or Tikhonov reconstruction of data `d δ = Matrix.toEuclideanLin K fTrue + η δ`
with `‖η δ‖ ≤ δ` converges to `fTrue` as `δ` tends to zero from above under
the parameter rule `α = δ ^ p` with `0 < p < 2`. -/
theorem tendsto_reconstructionError
    (K U V : Matrix n n ℝ) (s : n → ℝ) (fTrue : EuclideanSpace ℝ n)
    (d η : ℝ → EuclideanSpace ℝ n) (w : ℝ → ℝ → ℝ) {p : ℝ}
    (h_filter : w = SpectralFilter.tsvd ∨ w = SpectralFilter.tikhonov)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hp_pos : 0 < p)
    (hp_lt : p < 2)
    (h_data : ∀ {δ : ℝ}, 0 < δ → d δ = Matrix.toEuclideanLin K fTrue + η δ)
    (h_noise : ∀ {δ : ℝ}, 0 < δ → ‖η δ‖ ≤ δ) :
    Tendsto
      (fun δ : ℝ ↦ reconstruction U V s w (Real.rpow δ p) (d δ) - fTrue)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (0 : EuclideanSpace ℝ n)) := by
  have hId : Tendsto (fun δ : ℝ ↦ δ) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (0 : ℝ)) := by
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hPowToZero :
      Tendsto
        (fun δ : ℝ ↦ Real.rpow δ p)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (0 : ℝ)) :=
    Filter.Tendsto.rpow_const_nhds_zero hId hp_pos
  have hPowWithin :
      Tendsto
        (fun δ : ℝ ↦ Real.rpow δ p)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hPowToZero ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Real.rpow_pos_of_pos hδ p
  have hTrunc :
      Tendsto
        (fun δ : ℝ ↦
          truncationError
            (reconstruction U V s w (Real.rpow δ p))
            (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
            fTrue)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (0 : EuclideanSpace ℝ n)) :=
    (tendsto_truncationError K U V s fTrue w h_filter hU hV hK hs_pos).comp hPowWithin
  have hNoiseScalar :
      Tendsto
        (fun δ : ℝ ↦ δ / Real.sqrt (Real.rpow δ p))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (0 : ℝ)) :=
    Real.tendsto_div_sqrt_rpow_nhdsGT_zero hp_pos hp_lt
  have hNoiseBound :
      ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖noiseError (reconstruction U V s w (Real.rpow δ p)) (η δ)‖ ≤
          δ / Real.sqrt (Real.rpow δ p) := by
    -- The pointwise noise estimate specializes with `α = δ^p` on `0+`.
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hα_pos : 0 < Real.rpow δ p := Real.rpow_pos_of_pos hδ p
    exact norm_noiseError_le U V s (η δ) w h_filter hU hV hs_pos hα_pos (h_noise hδ)
  have hNoise :
      Tendsto
        (fun δ : ℝ ↦ noiseError (reconstruction U V s w (Real.rpow δ p)) (η δ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (0 : EuclideanSpace ℝ n)) :=
    squeeze_zero_norm' hNoiseBound hNoiseScalar
  have hSum :
      Tendsto
        (fun δ : ℝ ↦
          truncationError
            (reconstruction U V s w (Real.rpow δ p))
            (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
            fTrue +
          noiseError (reconstruction U V s w (Real.rpow δ p)) (η δ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (0 : EuclideanSpace ℝ n)) := by
    simpa using hTrunc.add hNoise
  -- Rewrite the actual reconstruction error into truncation plus propagated noise.
  refine Tendsto.congr' ?_ hSum
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simpa using
    (FilterRegularization.reconstructionError_eq_truncation_add_noise
      (K := LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
      (R := reconstruction U V s w (Real.rpow δ p))
      (fTrue := fTrue)
      (d := d δ)
      (η := η δ)
      (h_data hδ)).symm

end FilterRegularization
