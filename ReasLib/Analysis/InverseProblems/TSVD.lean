/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Matrix.EuclideanAction
public import ReasLib.Analysis.InverseProblems.RegularizationError
public import ReasLib.Analysis.InverseProblems.SpectralFilter
public import ReasLib.Analysis.InverseProblems.SpectralReconstruction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error bounds for truncated singular value decomposition

For a square singular value decomposition with positive singular values,
TSVD bounds the propagated noise by `δ / √α` at cutoff `α` and noise
level `δ`. A Gramian source witness bounds the bias by `α ‖w‖`. A
transpose source witness bounds it by `√α ‖z‖`. The corresponding a priori
cutoffs give error rates of order `δ^(2/3)` and `δ^(1/2)`, respectively.
For the transpose source condition the chosen cutoff minimizes the
displayed bias-plus-noise bound.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 1.
-/

public section

open scoped Matrix
open SpectralFilter

namespace FilterRegularization

universe u

variable {n : Type u}

/-- For positive cutoff `α` and singular value `s`, the squared TSVD residual
coefficient at `s ^ 2` is at most `α ^ 2`. -/
private theorem tsvd_residual_sq_le
    {α s : ℝ} (hα_pos : 0 < α) (_hs_pos : 0 < s) :
    (((1 - SpectralFilter.tsvd α (s ^ 2)) * s ^ 2) ^ 2) ≤ α ^ 2 := by
  by_cases hcut : α ≤ s ^ 2
  · -- In the retained branch the TSVD residual coefficient vanishes.
    simpa [SpectralFilter.tsvd_eq_one_of_le hcut] using (sq_nonneg α)
  · -- In the truncated branch the residual is exactly `s ^ 2`, which is `< α`.
    have hsq_lt : s ^ 2 < α := lt_of_not_ge hcut
    simpa [SpectralFilter.tsvd_eq_zero_of_lt hsq_lt] using
      (sq_le_sq₀ (sq_nonneg s) hα_pos.le).2 hsq_lt.le

/-- For `K = U * Matrix.diagonal s * Vᵀ` with orthogonal `U` and positive singular values,
TSVD reconstruction after the forward map acts by the filter weights in the right singular basis. -/
theorem tsvd_reconstructionMatrix_mul
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ) {α : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i) :
    reconstructionMatrix U V s tsvd α * K =
      V * Matrix.diagonal (fun i ↦ SpectralFilter.tsvd α (s i ^ 2)) * Vᵀ := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
  have hs_ne : ∀ i, s i ≠ 0 := fun i ↦ (hs_pos i).ne'
  -- The factor `s i` from `K` cancels the reciprocal built into `reconstructionMatrix`.
  calc
    reconstructionMatrix U V s tsvd α * K =
        (V * Matrix.diagonal (fun i ↦ SpectralFilter.tsvd α (s i ^ 2) / s i) * Uᵀ) *
          (U * Matrix.diagonal s * Vᵀ) := by
            rw [FilterRegularization.reconstructionMatrix_def, hK]
    _ = V *
          (Matrix.diagonal (fun i ↦ SpectralFilter.tsvd α (s i ^ 2) / s i) *
            (Uᵀ * U) * Matrix.diagonal s) *
          Vᵀ := by
            simp [Matrix.mul_assoc]
    _ = V *
          (Matrix.diagonal (fun i ↦ SpectralFilter.tsvd α (s i ^ 2) / s i) *
            Matrix.diagonal s) *
          Vᵀ := by
            rw [hUtU]
            simp [Matrix.mul_assoc]
    _ = V * Matrix.diagonal
          (fun i ↦ (SpectralFilter.tsvd α (s i ^ 2) / s i) * s i) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
    _ = V * Matrix.diagonal (fun i ↦ SpectralFilter.tsvd α (s i ^ 2)) * Vᵀ := by
          have hcoeff : (fun i ↦ (SpectralFilter.tsvd α (s i ^ 2) / s i) * s i) =
              (fun i ↦ SpectralFilter.tsvd α (s i ^ 2)) := by
            funext i
            exact div_mul_cancel₀ _ (hs_ne i)
          rw [hcoeff]

/-- For a square orthogonal SVD with positive singular values and positive cutoff `α`,
TSVD reconstruction propagates noise of norm at most `δ` to noise of norm at most
`δ / Real.sqrt α`. -/
theorem tsvd_noiseError_norm_le
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (η : EuclideanSpace ℝ n) {α δ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_pos : 0 < α)
    (h_noise : ‖η‖ ≤ δ) :
    ‖noiseError (reconstruction U V s tsvd α) η‖ ≤
      δ / Real.sqrt α := by
  let coeff : n → ℝ := fun i ↦ SpectralFilter.tsvd α (s i ^ 2) / s i
  let u : EuclideanSpace ℝ n := Matrix.toEuclideanLin Uᵀ η
  have hU_t : Uᵀ ∈ Matrix.orthogonalGroup n ℝ := by
    -- Orthogonality is stable under transpose, so the `Uᵀ` coordinates stay orthogonal.
    rw [Matrix.mem_orthogonalGroup_iff']
    simpa [Matrix.transpose_mul] using
      (Matrix.mem_orthogonalGroup_iff (n := n) (R := ℝ) (A := U)).1 hU
  have hδ_nonneg : 0 ≤ δ := le_trans (norm_nonneg _) h_noise
  have hcore :
      noiseError (reconstruction U V s tsvd α) η =
        Matrix.toEuclideanLin V (Matrix.toEuclideanLin (Matrix.diagonal coeff) u) := by
    -- Rewrite the propagated noise into orthogonal-diagonal coordinates.
    rw [FilterRegularization.noiseError_eq, FilterRegularization.reconstruction_apply,
      FilterRegularization.reconstructionMatrix_def, Matrix.mul_assoc]
    calc
      Matrix.toEuclideanLin (V * (Matrix.diagonal coeff * Uᵀ)) η =
          Matrix.toEuclideanLin V
            (Matrix.toEuclideanLin (Matrix.diagonal coeff * Uᵀ) η) := by
            simpa using
              (Matrix.toEuclideanLin_mul_apply V (Matrix.diagonal coeff * Uᵀ) η).symm
      _ = Matrix.toEuclideanLin V (Matrix.toEuclideanLin (Matrix.diagonal coeff) u) := by
            congr 1
            simpa [u] using
              (Matrix.toEuclideanLin_mul_apply (Matrix.diagonal coeff) Uᵀ η).symm
  have hdiag_sq :
      ‖Matrix.toEuclideanLin (Matrix.diagonal coeff) u‖ ^ 2 ≤
        (1 / Real.sqrt α) ^ 2 * ‖u‖ ^ 2 := by
    -- Apply the scalar TSVD inverse bound on each diagonal entry.
    refine Matrix.toEuclideanLin_diagonal_norm_sq_le coeff u ?_
    intro i
    have hcoeff_nonneg : 0 ≤ coeff i := by
      by_cases hcut : α ≤ s i ^ 2
      · simp [coeff, SpectralFilter.tsvd, hcut, (hs_pos i).le]
      · simp [coeff, SpectralFilter.tsvd, hcut]
    have hcoeff_le : coeff i ≤ 1 / Real.sqrt α := by
      simpa [coeff] using SpectralFilter.tsvdInverseBound hα_pos (hs_pos i)
    exact (sq_le_sq₀ hcoeff_nonneg (by positivity)).2 hcoeff_le
  have hu_sq : ‖u‖ ^ 2 = ‖η‖ ^ 2 := by
    -- The intermediate `Uᵀ` basis change preserves the Euclidean norm.
    simpa [u] using Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal Uᵀ hU_t η
  have hnoise_sq : ‖η‖ ^ 2 ≤ δ ^ 2 := by
    -- Squaring the noise bound is safe because both sides are nonnegative.
    exact (sq_le_sq₀ (norm_nonneg η) hδ_nonneg).2 h_noise
  have hbound_sq :
      ‖noiseError (reconstruction U V s tsvd α) η‖ ^ 2 ≤
        (δ / Real.sqrt α) ^ 2 := by
    -- Remove the orthogonal factors and compare the remaining diagonal action.
    rw [hcore]
    rw [Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal V hV
      (Matrix.toEuclideanLin (Matrix.diagonal coeff) u)]
    have hsq : ‖Matrix.toEuclideanLin (Matrix.diagonal coeff) u‖ ^ 2 ≤
        (1 / Real.sqrt α) ^ 2 * δ ^ 2 := by
      exact hdiag_sq.trans (hu_sq.symm ▸ mul_le_mul_of_nonneg_left hnoise_sq
        (sq_nonneg (1 / Real.sqrt α)))
    have hrewrite :
        (1 / Real.sqrt α) ^ 2 * δ ^ 2 = (δ / Real.sqrt α) ^ 2 := by
      ring_nf
    rwa [← hrewrite]
  have hrhs_nonneg : 0 ≤ δ / Real.sqrt α := by
    exact div_nonneg hδ_nonneg (le_of_lt (Real.sqrt_pos_of_pos hα_pos))
  -- The squared estimate upgrades to the desired norm estimate.
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).1 hbound_sq

/-- In an orthogonal SVD, the Gramian source condition acts in the right singular
coordinates by multiplying each coordinate of the witness by `s i ^ 2`. -/
private theorem gramian_source_to_right_coordinates
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue w : EuclideanSpace ℝ n)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w) :
    Matrix.toEuclideanLin Vᵀ fTrue =
      Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ s i ^ 2))
        (Matrix.toEuclideanLin Vᵀ w) := by
  -- Rewrite the Gramian through the right-singular basis before canceling the outer `V`.
  rw [h_source, Matrix.transpose_mul_self_eq_svd_sq K U V s hU hK]
  calc
    Matrix.toEuclideanLin Vᵀ
        (Matrix.toEuclideanLin (V * Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ) w) =
      Matrix.toEuclideanLin Vᵀ
        (Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ) w)) := by
            congr 1
            symm
            simpa [Matrix.mul_assoc] using
              (Matrix.toEuclideanLin_mul_apply V
                (Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ) w)
    _ = Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ) w := by
          exact Matrix.toEuclideanLin_transpose_apply_of_orthogonal V hV _
    _ = Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ s i ^ 2))
          (Matrix.toEuclideanLin Vᵀ w) := by
            symm
            simpa [Matrix.mul_assoc] using
              (Matrix.toEuclideanLin_mul_apply (Matrix.diagonal (fun i ↦ s i ^ 2)) Vᵀ w)

/-- For a square orthogonal SVD with positive singular values and Gramian source witness `w`,
the TSVD bias acts on the right singular coordinates of `w` by the signed coefficients
`(SpectralFilter.tsvd α (s i ^ 2) - 1) * s i ^ 2`, then returns to the original basis. -/
theorem tsvd_gramian_truncationError_eq_diagonal
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue w : EuclideanSpace ℝ n) {α : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w) :
    truncationError
        (reconstruction U V s tsvd α)
        (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
        fTrue =
      Matrix.toEuclideanLin V
        (Matrix.toEuclideanLin
          (Matrix.diagonal
            (fun i ↦ (SpectralFilter.tsvd α (s i ^ 2) - 1) * s i ^ 2))
          (Matrix.toEuclideanLin Vᵀ w)) := by
  let dWeight : n → ℝ := fun i ↦ SpectralFilter.tsvd α (s i ^ 2)
  let dBias : n → ℝ := fun i ↦ SpectralFilter.tsvd α (s i ^ 2) - 1
  let y : EuclideanSpace ℝ n := Matrix.toEuclideanLin Vᵀ fTrue
  let u : EuclideanSpace ℝ n := Matrix.toEuclideanLin Vᵀ w
  have hOperatorOnData :
      reconstruction U V s tsvd α (Matrix.toEuclideanLin K fTrue) =
        Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin
            (Matrix.diagonal dWeight)
            y) := by
    -- Rewrite the reconstructed forward data into orthogonal-diagonal coordinates.
    rw [FilterRegularization.reconstruction_apply]
    calc
      Matrix.toEuclideanLin (reconstructionMatrix U V s tsvd α) (Matrix.toEuclideanLin K fTrue) =
          Matrix.toEuclideanLin (reconstructionMatrix U V s tsvd α * K) fTrue :=
            Matrix.toEuclideanLin_mul_apply (reconstructionMatrix U V s tsvd α) K fTrue
      _ = Matrix.toEuclideanLin (V * Matrix.diagonal dWeight * Vᵀ) fTrue := by
            rw [tsvd_reconstructionMatrix_mul K U V s hU hK hs_pos]
      _ = Matrix.toEuclideanLin V
            (Matrix.toEuclideanLin
              (Matrix.diagonal dWeight)
              y) := by
            calc
              Matrix.toEuclideanLin (V * Matrix.diagonal dWeight * Vᵀ) fTrue =
                  Matrix.toEuclideanLin (V * Matrix.diagonal dWeight) y := by
                      simpa [y, Matrix.mul_assoc] using
                        (Matrix.toEuclideanLin_mul_apply (V * Matrix.diagonal dWeight) Vᵀ fTrue).symm
              _ = Matrix.toEuclideanLin V
                    (Matrix.toEuclideanLin
                      (Matrix.diagonal dWeight)
                      y) := by
                        simpa [y, Matrix.mul_assoc] using
                          (Matrix.toEuclideanLin_mul_apply V
                            (Matrix.diagonal dWeight)
                            y).symm
  have hTrue :
      fTrue = Matrix.toEuclideanLin V y := by
    -- Recover `fTrue` from its `Vᵀ` coordinates using orthogonality.
    simpa [y] using (Matrix.toEuclideanLin_apply_transpose_of_orthogonal V hV fTrue).symm
  have hy_source :
      y = Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ s i ^ 2)) u := by
    -- Transport the Gramian source condition into the `Vᵀ` basis once and for all.
    simpa [y, u] using
      gramian_source_to_right_coordinates K U V s fTrue w hU hV hK h_source
  -- Keep the subtraction under the outer orthogonal map and rewrite the diagonal bias.
  rw [truncationError_eq, _root_.sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]
  calc
    reconstruction U V s tsvd α (Matrix.toEuclideanLin K fTrue) - fTrue =
        Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin
            (Matrix.diagonal dWeight)
            y) -
          Matrix.toEuclideanLin V y := by
            rw [hOperatorOnData]
            exact congrArg (fun x ↦ Matrix.toEuclideanLin V
              (Matrix.toEuclideanLin (Matrix.diagonal dWeight) y) - x) hTrue
    _ = Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin
            (Matrix.diagonal dWeight)
            y - y) := by
          simpa using
            (Matrix.toEuclideanLin V).map_sub
              (Matrix.toEuclideanLin
                (Matrix.diagonal dWeight)
                y)
              y
    _ = Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin
            (Matrix.diagonal dBias)
            y) := by
              congr 1
              ext i
              dsimp [y]
              change
                ((Matrix.diagonal dWeight *ᵥ (Vᵀ *ᵥ fTrue.ofLp)) i - (Vᵀ *ᵥ fTrue.ofLp) i =
                  (Matrix.diagonal dBias *ᵥ (Vᵀ *ᵥ fTrue.ofLp)) i)
              rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
              simp only [dBias, dWeight, sub_mul, one_mul]
    _ = Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin
            (Matrix.diagonal (fun i ↦ dBias i * s i ^ 2))
            u) := by
              rw [hy_source]
              congr 1
              rw [Matrix.toEuclideanLin_mul_apply, Matrix.diagonal_mul_diagonal]
    _ = Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin
            (Matrix.diagonal
              (fun i ↦ (SpectralFilter.tsvd α (s i ^ 2) - 1) * s i ^ 2))
            (Matrix.toEuclideanLin Vᵀ w)) := by
              simp [dBias, u]

/-- For a square orthogonal SVD with positive singular values, positive cutoff `α`, and
Gramian source witness `w`, the TSVD truncation bias has norm at most `α * ‖w‖`. -/
theorem tsvd_gramian_truncationError_norm_le
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue w : EuclideanSpace ℝ n) {α : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_pos : 0 < α)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w) :
    ‖truncationError
        (reconstruction U V s tsvd α)
        (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
        fTrue‖ ≤
      α * ‖w‖ := by
  let coeff : n → ℝ := fun i ↦ (SpectralFilter.tsvd α (s i ^ 2) - 1) * s i ^ 2
  let u : EuclideanSpace ℝ n := Matrix.toEuclideanLin Vᵀ w
  have hV_t : Vᵀ ∈ Matrix.orthogonalGroup n ℝ := by
    -- The right-singular basis remains orthogonal after transpose.
    rw [Matrix.mem_orthogonalGroup_iff']
    simpa [Matrix.transpose_mul] using
      (Matrix.mem_orthogonalGroup_iff (n := n) (R := ℝ) (A := V)).1 hV
  have hu_sq : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by
    -- Passing to `Vᵀ` coordinates preserves the Euclidean norm of the source witness.
    simpa [u] using Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal Vᵀ hV_t w
  have hdiag_sq :
      ‖Matrix.toEuclideanLin (Matrix.diagonal coeff) u‖ ^ 2 ≤
        α ^ 2 * ‖u‖ ^ 2 := by
    -- The scalar TSVD residual bound applies coordinatewise after diagonalization.
    refine Matrix.toEuclideanLin_diagonal_norm_sq_le coeff u ?_
    intro i
    have hscalar := tsvd_residual_sq_le hα_pos (hs_pos i)
    calc
      (coeff i) ^ 2 = ((1 - SpectralFilter.tsvd α (s i ^ 2)) * s i ^ 2) ^ 2 := by
        dsimp [coeff]
        ring
      _ ≤ α ^ 2 := hscalar
  have hbound_sq :
      ‖truncationError
          (reconstruction U V s tsvd α)
          (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
          fTrue‖ ^ 2 ≤
        (α * ‖w‖) ^ 2 := by
    -- Keep the full truncation term behind the diagonal-form helper.
    rw [tsvd_gramian_truncationError_eq_diagonal K U V s fTrue w hU hV hK hs_pos h_source]
    rw [Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal V hV
      (Matrix.toEuclideanLin (Matrix.diagonal coeff) u)]
    have hsq := hdiag_sq
    rw [hu_sq] at hsq
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq
  have hrhs_nonneg : 0 ≤ α * ‖w‖ := by positivity
  -- The squared bound converts back to the claimed norm estimate.
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).1 hbound_sq

/-- For a square orthogonal SVD with positive singular values, Gramian source witness `w`,
and noise of norm at most `δ`, the TSVD error at positive cutoff `α` has norm at most
`α * ‖w‖ + δ / Real.sqrt α`. -/
theorem tsvd_gramian_error_norm_le
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue w d η : EuclideanSpace ℝ n) {α δ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_pos : 0 < α)
    (h_data : d = K.toEuclideanLin fTrue + η)
    (h_noise : ‖η‖ ≤ δ)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w) :
    ‖reconstruction U V s tsvd α d - fTrue‖ ≤
      α * ‖w‖ + δ / Real.sqrt α := by
  have h_decomp :
      reconstruction U V s tsvd α d - fTrue =
        truncationError
            (reconstruction U V s tsvd α)
            (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
            fTrue +
          noiseError (reconstruction U V s tsvd α) η :=
    reconstructionError_eq_truncation_add_noise h_data
  have h_trunc :
      ‖truncationError
          (reconstruction U V s tsvd α)
          (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
          fTrue‖ ≤
        α * ‖w‖ :=
    tsvd_gramian_truncationError_norm_le K U V s fTrue w hU hV hK hs_pos hα_pos h_source
  have h_noise_term :
      ‖noiseError (reconstruction U V s tsvd α) η‖ ≤ δ / Real.sqrt α :=
    tsvd_noiseError_norm_le K U V s η hU hV hK hs_pos hα_pos h_noise
  calc
    ‖reconstruction U V s tsvd α d - fTrue‖ =
        ‖truncationError
            (reconstruction U V s tsvd α)
            (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
            fTrue +
          noiseError (reconstruction U V s tsvd α) η‖ := by
            rw [h_decomp]
    _ ≤ ‖truncationError
            (reconstruction U V s tsvd α)
            (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
            fTrue‖ +
          ‖noiseError (reconstruction U V s tsvd α) η‖ := by
            exact norm_add_le _ _
    _ ≤ α * ‖w‖ + δ / Real.sqrt α := by
          gcongr

/-- For positive noise level `δ` and positive source norm `sourceNorm`, the a priori cutoff
`α = (δ / sourceNorm) ^ (2 / 3 : ℝ)` gives
`α * sourceNorm + δ / Real.sqrt α ≤ 2 * sourceNorm ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ)`. -/
theorem bias_add_noise_le_of_aPriori_cutoff
    (sourceNorm : ℝ) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hSourceNorm_pos : 0 < sourceNorm) :
    Real.rpow (δ / sourceNorm) (2 / 3 : ℝ) * sourceNorm +
        δ / Real.sqrt (Real.rpow (δ / sourceNorm) (2 / 3 : ℝ)) ≤
      2 * Real.rpow sourceNorm (1 / 3 : ℝ) * Real.rpow δ (2 / 3 : ℝ) := by
  let x : ℝ := δ / sourceNorm
  have hx_pos : 0 < x := by
    -- The a priori parameter is built from the positive ratio `δ / sourceNorm`.
    exact div_pos hδ_pos hSourceNorm_pos
  have hx_nonneg : 0 ≤ x := le_of_lt hx_pos
  have hδ_eq : sourceNorm * x = δ := by
    -- This rewrites the source/noise ratio back to the original noise level.
    dsimp [x]
    field_simp [hSourceNorm_pos.ne']
  have hsqrt :
      Real.sqrt (Real.rpow x (2 / 3 : ℝ)) = Real.rpow x (1 / 3 : ℝ) := by
    -- `sqrt (x^(2/3)) = x^(1/3)` for the positive ratio `x`.
    rw [Real.sqrt_eq_rpow]
    calc
      Real.rpow (Real.rpow x (2 / 3 : ℝ)) (1 / 2 : ℝ) =
          Real.rpow x ((2 / 3 : ℝ) * (1 / 2 : ℝ)) := by
            symm
            exact Real.rpow_mul hx_nonneg (2 / 3 : ℝ) (1 / 2 : ℝ)
      _ = Real.rpow x (1 / 3 : ℝ) := by
        congr 1
        norm_num
  have hx_sub :
      x / Real.rpow x (1 / 3 : ℝ) = Real.rpow x (2 / 3 : ℝ) := by
    -- Normalize the quotient to the exponent difference `1 - 1/3 = 2/3`.
    calc
      x / Real.rpow x (1 / 3 : ℝ) = x ^ (1 : ℝ) / x ^ (1 / 3 : ℝ) := by
            simp
      _ = x ^ ((1 : ℝ) - 1 / 3) := by
            rw [← Real.rpow_sub hx_pos (1 : ℝ) (1 / 3 : ℝ)]
      _ = Real.rpow x (2 / 3 : ℝ) := by
            congr 1
            norm_num
  have hsource_split :
      sourceNorm = Real.rpow sourceNorm (1 / 3 : ℝ) * Real.rpow sourceNorm (2 / 3 : ℝ) := by
    -- Split `sourceNorm` into the exponents needed to match the right-hand side.
    calc
      sourceNorm = sourceNorm ^ (1 : ℝ) := by
        simpa using (Real.rpow_one sourceNorm).symm
      _ = Real.rpow sourceNorm ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := by
        congr 1
        norm_num
      _ = Real.rpow sourceNorm (1 / 3 : ℝ) * Real.rpow sourceNorm (2 / 3 : ℝ) := by
        simpa using (Real.rpow_add hSourceNorm_pos (1 / 3 : ℝ) (2 / 3 : ℝ))
  have hmul :
      Real.rpow (sourceNorm * x) (2 / 3 : ℝ) =
        Real.rpow sourceNorm (2 / 3 : ℝ) * Real.rpow x (2 / 3 : ℝ) := by
    -- The positive factors let us distribute the `2/3` power across the product.
    simpa using
      (Real.mul_rpow (le_of_lt hSourceNorm_pos) hx_nonneg (z := (2 / 3 : ℝ)))
  have hterm :
      sourceNorm * Real.rpow x (2 / 3 : ℝ) =
        Real.rpow sourceNorm (1 / 3 : ℝ) * Real.rpow δ (2 / 3 : ℝ) := by
    -- Both summands of the objective reduce to the same monomial.
    calc
      sourceNorm * Real.rpow x (2 / 3 : ℝ) =
          (Real.rpow sourceNorm (1 / 3 : ℝ) * Real.rpow sourceNorm (2 / 3 : ℝ)) *
            Real.rpow x (2 / 3 : ℝ) := by
              conv_lhs => rw [hsource_split]
      _ = Real.rpow sourceNorm (1 / 3 : ℝ) *
            (Real.rpow sourceNorm (2 / 3 : ℝ) * Real.rpow x (2 / 3 : ℝ)) := by
              ring
      _ = Real.rpow sourceNorm (1 / 3 : ℝ) *
            Real.rpow (sourceNorm * x) (2 / 3 : ℝ) := by
              rw [hmul]
      _ = Real.rpow sourceNorm (1 / 3 : ℝ) * Real.rpow δ (2 / 3 : ℝ) := by
              rw [hδ_eq]
  have hobjective :
      Real.rpow (δ / sourceNorm) (2 / 3 : ℝ) * sourceNorm +
          δ / Real.sqrt (Real.rpow (δ / sourceNorm) (2 / 3 : ℝ)) =
        2 * Real.rpow sourceNorm (1 / 3 : ℝ) * Real.rpow δ (2 / 3 : ℝ) := by
    -- Rewrite both pieces through the common monomial from `hterm`.
    calc
      Real.rpow (δ / sourceNorm) (2 / 3 : ℝ) * sourceNorm +
          δ / Real.sqrt (Real.rpow (δ / sourceNorm) (2 / 3 : ℝ))
          = sourceNorm * Real.rpow x (2 / 3 : ℝ) +
              δ / Real.rpow x (1 / 3 : ℝ) := by
                rw [hsqrt]
                ring
      _ = sourceNorm * Real.rpow x (2 / 3 : ℝ) +
            sourceNorm * Real.rpow x (2 / 3 : ℝ) := by
              rw [← hδ_eq, mul_div_assoc, hx_sub]
      _ = 2 * (sourceNorm * Real.rpow x (2 / 3 : ℝ)) := by ring
      _ = 2 * Real.rpow sourceNorm (1 / 3 : ℝ) * Real.rpow δ (2 / 3 : ℝ) := by
            rw [hterm]
            ring
  exact le_of_eq hobjective

/-- For a square orthogonal SVD with positive singular values, noise of norm at most `δ > 0`,
and a Gramian source witness `w` of positive norm, the a priori cutoff
`(δ / ‖w‖) ^ (2 / 3 : ℝ)` gives TSVD error of norm at most
`2 * ‖w‖ ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ)`. -/
theorem tsvd_gramian_error_norm_le_of_aPriori_cutoff
    [Fintype n] [DecidableEq n]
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
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w) :
    ‖reconstruction U V s tsvd (Real.rpow (δ / ‖w‖) (2 / 3 : ℝ)) d - fTrue‖ ≤
      2 * Real.rpow ‖w‖ (1 / 3 : ℝ) * Real.rpow δ (2 / 3 : ℝ) := by
  have hα_pos : 0 < Real.rpow (δ / ‖w‖) (2 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos hδ_pos hw_pos) _
  calc
    ‖reconstruction U V s tsvd (Real.rpow (δ / ‖w‖) (2 / 3 : ℝ)) d - fTrue‖ ≤
      Real.rpow (δ / ‖w‖) (2 / 3 : ℝ) * ‖w‖ +
        δ / Real.sqrt (Real.rpow (δ / ‖w‖) (2 / 3 : ℝ)) :=
      tsvd_gramian_error_norm_le K U V s fTrue w d η
        hU hV hK hs_pos hα_pos h_data h_noise h_source
    _ ≤ 2 * Real.rpow ‖w‖ (1 / 3 : ℝ) * Real.rpow δ (2 / 3 : ℝ) :=
      bias_add_noise_le_of_aPriori_cutoff ‖w‖ hδ_pos hw_pos

/-- For positive noise level `δ` and positive source norm `sourceNorm`, the sum of the
square-root bias bound and inverse square-root noise bound at the cutoff
`δ / sourceNorm` equals `2 * Real.sqrt sourceNorm * Real.sqrt δ`. -/
theorem sqrt_bias_add_noise_eq_at_ratio
    (sourceNorm : ℝ) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hSourceNorm_pos : 0 < sourceNorm) :
    Real.sqrt (δ / sourceNorm) * sourceNorm + δ / Real.sqrt (δ / sourceNorm) =
      2 * Real.sqrt sourceNorm * Real.sqrt δ := by
  have hSource := Real.sq_sqrt hSourceNorm_pos.le
  have hDelta := Real.sq_sqrt hδ_pos.le
  have hSource_ne : Real.sqrt sourceNorm ≠ 0 := (Real.sqrt_pos_of_pos hSourceNorm_pos).ne'
  have hDelta_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos_of_pos hδ_pos).ne'
  rw [Real.sqrt_div hδ_pos.le]
  have hbias : Real.sqrt δ / Real.sqrt sourceNorm * sourceNorm =
      Real.sqrt δ * Real.sqrt sourceNorm := by
    rw [div_mul_eq_mul_div₀]
    apply (div_eq_iff hSource_ne).2
    rw [mul_assoc, ← pow_two, hSource]
  have hnoise : δ / (Real.sqrt δ / Real.sqrt sourceNorm) =
      Real.sqrt δ * Real.sqrt sourceNorm := by
    rw [div_div_eq_mul_div]
    apply (div_eq_iff hDelta_ne).2
    rw [mul_right_comm, ← pow_two, hDelta]
  rw [hbias, hnoise]
  ring

/-- For a square orthogonal SVD with positive singular values and cutoff `α > 0`,
the transpose source condition `fTrue = (Kᵀ).toEuclideanLin z` bounds the squared
TSVD truncation error by `α * ‖z‖ ^ 2`. -/
theorem tsvd_transpose_truncationError_norm_sq_le
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue z : EuclideanSpace ℝ n) {α : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_pos : 0 < α)
    (h_source : fTrue = (Kᵀ).toEuclideanLin z) :
    ‖truncationError
        (reconstruction U V s tsvd α)
        (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
        fTrue‖ ^ 2 ≤
      α * ‖z‖ ^ 2 := by
  let u : EuclideanSpace ℝ n := Matrix.toEuclideanLin Uᵀ z
  let bias : n → ℝ := fun i ↦ tsvd α (s i ^ 2) - 1
  let coeff : n → ℝ := fun i ↦ bias i * s i
  have hK_transpose : Kᵀ = V * (Matrix.diagonal s * Uᵀ) := by
    rw [hK]
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hVt_fTrue : Matrix.toEuclideanLin Vᵀ fTrue =
      Matrix.toEuclideanLin (Matrix.diagonal s) u := by
    rw [h_source, hK_transpose, ← Matrix.toEuclideanLin_mul_apply V,
      Matrix.toEuclideanLin_transpose_apply_of_orthogonal V hV,
      ← Matrix.toEuclideanLin_mul_apply (Matrix.diagonal s)]
  have hdiag :
      ‖Matrix.toEuclideanLin (Matrix.diagonal coeff) u‖ ^ 2 ≤
        (Real.sqrt α) ^ 2 * ‖u‖ ^ 2 := by
    refine Matrix.toEuclideanLin_diagonal_norm_sq_le coeff u fun i ↦ ?_
    simpa only [coeff, bias, mul_pow, Real.sq_sqrt hα_pos.le] using
      SpectralFilter.tsvd_bias_coeff_sq_le hα_pos (hs_pos i)
  have hu : ‖u‖ ^ 2 = ‖z‖ ^ 2 :=
    Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal Uᵀ (Matrix.transpose_mem_orthogonalGroup U hU) z
  rw [truncationError_eq_diagonal_bias K U V s fTrue tsvd α hU hV hK hs_pos,
    hVt_fTrue, Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal V hV]
  change ‖Matrix.toEuclideanLin (Matrix.diagonal bias)
    (Matrix.toEuclideanLin (Matrix.diagonal s) u)‖ ^ 2 ≤ α * ‖z‖ ^ 2
  rw [Matrix.toEuclideanLin_mul_apply, Matrix.diagonal_mul_diagonal]
  simpa only [coeff, Real.sq_sqrt hα_pos.le, hu] using hdiag

/-- For a square orthogonal SVD with positive singular values, cutoff `α > 0`,
transpose source witness `z`, and additive noise of norm at most `δ`, the
TSVD reconstruction error has norm at most `Real.sqrt α * ‖z‖ + δ / Real.sqrt α`. -/
theorem tsvd_transpose_error_norm_le
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue z d η : EuclideanSpace ℝ n) {α δ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_pos : 0 < α)
    (h_data : d = K.toEuclideanLin fTrue + η)
    (h_noise : ‖η‖ ≤ δ)
    (h_source : fTrue = (Kᵀ).toEuclideanLin z) :
    ‖reconstruction U V s tsvd α d - fTrue‖ ≤
      Real.sqrt α * ‖z‖ + δ / Real.sqrt α := by
  have hdecomp :
      reconstruction U V s tsvd α d - fTrue =
        truncationError
          (reconstruction U V s tsvd α)
          (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
          fTrue +
        noiseError (reconstruction U V s tsvd α) η :=
    FilterRegularization.reconstructionError_eq_truncation_add_noise h_data
  have htruncSq :
      ‖truncationError
          (reconstruction U V s tsvd α)
          (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
          fTrue‖ ^ 2 ≤
        (Real.sqrt α * ‖z‖) ^ 2 := by
    -- Convert the squared truncation estimate into the square of the target bound.
    calc
      ‖truncationError
          (reconstruction U V s tsvd α)
          (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
          fTrue‖ ^ 2
        ≤ α * ‖z‖ ^ 2 :=
          tsvd_transpose_truncationError_norm_sq_le K U V s fTrue z
            hU hV hK hs_pos hα_pos h_source
      _ = (Real.sqrt α * ‖z‖) ^ 2 := by
            have hsqrt : (Real.sqrt α) ^ 2 = α := by
              simpa using (Real.sq_sqrt hα_pos.le)
            calc
              α * ‖z‖ ^ 2 = (Real.sqrt α) ^ 2 * ‖z‖ ^ 2 := by rw [hsqrt]
              _ = (Real.sqrt α * ‖z‖) ^ 2 := by ring
  have htrunc :
      ‖truncationError
          (reconstruction U V s tsvd α)
          (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
          fTrue‖ ≤
        Real.sqrt α * ‖z‖ := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 htruncSq
  have hnoiseBound :
      ‖noiseError (reconstruction U V s tsvd α) η‖ ≤ δ / Real.sqrt α :=
    tsvd_noiseError_norm_le K U V s η hU hV hK hs_pos hα_pos h_noise
  -- Combine the truncation and noise pieces through the standard error decomposition.
  calc
    ‖reconstruction U V s tsvd α d - fTrue‖
      = ‖truncationError
            (reconstruction U V s tsvd α)
            (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
            fTrue +
          noiseError (reconstruction U V s tsvd α) η‖ := by
            rw [hdecomp]
    _ ≤ ‖truncationError
            (reconstruction U V s tsvd α)
            (LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin K)
            fTrue‖ +
          ‖noiseError (reconstruction U V s tsvd α) η‖ := norm_add_le _ _
    _ ≤ Real.sqrt α * ‖z‖ + δ / Real.sqrt α := by
          exact add_le_add htrunc hnoiseBound

/-- For positive noise level `δ` and positive source norm `sourceNorm`, the cutoff
`δ / sourceNorm` minimizes `Real.sqrt α * sourceNorm + δ / Real.sqrt α` over
positive cutoffs `α`. -/
theorem sqrt_bias_add_noise_min_at_ratio
    (sourceNorm : ℝ) {α δ : ℝ}
    (hδ_pos : 0 < δ)
    (hSourceNorm_pos : 0 < sourceNorm)
    (hα_pos : 0 < α) :
    Real.sqrt (δ / sourceNorm) * sourceNorm + δ / Real.sqrt (δ / sourceNorm) ≤
      Real.sqrt α * sourceNorm + δ / Real.sqrt α := by
  have ha_nonneg : 0 ≤ Real.sqrt α * sourceNorm := by
    positivity
  have hb_nonneg : 0 ≤ δ / Real.sqrt α := by
    positivity
  have hsymmetric :
      2 * Real.sqrt sourceNorm * Real.sqrt δ =
        2 * Real.sqrt (Real.sqrt α * sourceNorm) * Real.sqrt (δ / Real.sqrt α) := by
    have hsqrtAlpha_ne : Real.sqrt α ≠ 0 := by
      exact (Real.sqrt_ne_zero hα_pos.le).2 hα_pos.ne'
    -- Rewrite the geometric mean of the two objective terms into the source/noise form.
    calc
      2 * Real.sqrt sourceNorm * Real.sqrt δ
        = 2 * Real.sqrt (sourceNorm * δ) := by
            rw [Real.sqrt_mul hSourceNorm_pos.le]
            ring
      _ = 2 * Real.sqrt ((Real.sqrt α * sourceNorm) * (δ / Real.sqrt α)) := by
            congr 1
            field_simp [hsqrtAlpha_ne]
      _ = 2 * Real.sqrt (Real.sqrt α * sourceNorm) * Real.sqrt (δ / Real.sqrt α) := by
            rw [Real.sqrt_mul ha_nonneg]
            ring
  have hAMGM :
      2 * Real.sqrt (Real.sqrt α * sourceNorm) * Real.sqrt (δ / Real.sqrt α) ≤
        Real.sqrt α * sourceNorm + δ / Real.sqrt α := by
    calc
      2 * Real.sqrt (Real.sqrt α * sourceNorm) * Real.sqrt (δ / Real.sqrt α)
        ≤ (Real.sqrt (Real.sqrt α * sourceNorm)) ^ 2 +
            (Real.sqrt (δ / Real.sqrt α)) ^ 2 := by
              simpa [pow_two, two_mul, mul_assoc, mul_left_comm, mul_comm] using
                two_mul_le_add_sq (Real.sqrt (Real.sqrt α * sourceNorm))
                  (Real.sqrt (δ / Real.sqrt α))
      _ = Real.sqrt α * sourceNorm + δ / Real.sqrt α := by
            rw [Real.sq_sqrt ha_nonneg, Real.sq_sqrt hb_nonneg]
  -- Evaluate the objective at the a priori choice and apply AM-GM to the general parameter.
  calc
    Real.sqrt (δ / sourceNorm) * sourceNorm + δ / Real.sqrt (δ / sourceNorm)
      = 2 * Real.sqrt sourceNorm * Real.sqrt δ :=
          sqrt_bias_add_noise_eq_at_ratio sourceNorm hδ_pos hSourceNorm_pos
    _ = 2 * Real.sqrt (Real.sqrt α * sourceNorm) * Real.sqrt (δ / Real.sqrt α) :=
          hsymmetric
    _ ≤ Real.sqrt α * sourceNorm + δ / Real.sqrt α := hAMGM

/-- For a square orthogonal SVD with positive singular values, transpose source witness
`z` of positive norm, and additive noise of norm at most `δ > 0`, the a priori
TSVD cutoff `δ / ‖z‖` gives a reconstruction error of norm at most
`2 * Real.sqrt ‖z‖ * Real.sqrt δ`. -/
theorem tsvd_transpose_error_norm_le_of_aPriori_cutoff
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue z d η : EuclideanSpace ℝ n) {δ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hδ_pos : 0 < δ)
    (hz_pos : 0 < ‖z‖)
    (h_data : d = K.toEuclideanLin fTrue + η)
    (h_noise : ‖η‖ ≤ δ)
    (h_source : fTrue = (Kᵀ).toEuclideanLin z) :
    ‖reconstruction U V s tsvd (δ / ‖z‖) d - fTrue‖ ≤
      2 * Real.sqrt ‖z‖ * Real.sqrt δ := by
  have hα_pos : 0 < δ / ‖z‖ := div_pos hδ_pos hz_pos
  -- Apply the pre-optimization estimate at the a priori parameter and then minimize the scalar objective.
  calc
    ‖reconstruction U V s tsvd (δ / ‖z‖) d - fTrue‖ ≤
      Real.sqrt (δ / ‖z‖) * ‖z‖ + δ / Real.sqrt (δ / ‖z‖) :=
        tsvd_transpose_error_norm_le K U V s fTrue z d η
          hU hV hK hs_pos hα_pos h_data h_noise h_source
    _ = 2 * Real.sqrt ‖z‖ * Real.sqrt δ :=
          sqrt_bias_add_noise_eq_at_ratio ‖z‖ hδ_pos hz_pos

end FilterRegularization
