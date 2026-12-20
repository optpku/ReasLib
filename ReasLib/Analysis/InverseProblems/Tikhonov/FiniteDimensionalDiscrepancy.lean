/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Applications.Tikhonov
import ReasLib.Analysis.InverseProblems.SpectralRepresentation
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional Tikhonov discrepancy

An orthogonal singular value decomposition gives coordinate formulas for the
fitted data and residual. For a square matrix with positive singular values,
the squared residual is a sum of squared left-singular data coordinates weighted
by `(α / (s i ^ 2 + α)) ^ 2`. For nonzero data this sum grows strictly from zero
toward the squared data norm, yielding a unique nonnegative discrepancy
parameter for every noise level `0 ≤ δ < ‖d‖`.

The selected reconstruction has norm at most that of any reference vector with
residual norm `δ`. If the reference vector is `Kᵀ z`, the squared reconstruction
error is bounded by `4 * δ * ‖z‖`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 1.
-/

public section

noncomputable section

namespace Tikhonov

open Filter
open scoped BigOperators Matrix Topology

universe u v

variable {m : Type u} {n : Type v}
variable [Fintype m] [DecidableEq m]
variable [Fintype n] [DecidableEq n]

/-- A square orthogonal factorization with all singular values positive gives exact data
fit at parameter zero, so the Tikhonov discrepancy vanishes. -/
theorem discrepancy_zero_eq_zero_of_svd_pos
    (K U V : Matrix n n ℝ) (s : n → ℝ) (d : EuclideanSpace ℝ n)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i) :
    Tikhonov.discrepancy K d 0 = 0 := by
  have hK_det : IsUnit K.det := Matrix.isUnit_det_of_svd_pos K U V s hU hV hK hs_pos
  have hGram_det : IsUnit ((Kᵀ * K).det) := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using
      (Matrix.isUnit_det_transpose K hK_det).mul hK_det
  have hData_det : IsUnit ((K * Kᵀ).det) := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using
      hK_det.mul (Matrix.isUnit_det_transpose K hK_det)
  let y := K.toEuclideanLin (Tikhonov.reconstruction K 0 d)
  have hActual :
      (K * Kᵀ).toEuclideanLin y = (K * Kᵀ).toEuclideanLin d := by
    -- At `α = 0`, the data-space normal equation reduces to `K Kᵀ y = K Kᵀ d`.
    have hGram_det' : IsUnit ((Kᵀ * K + (0 : ℝ) • (1 : Matrix n n ℝ)).det) := by
      simpa using hGram_det
    simpa [y] using Tikhonov.dataNormalEquation K d 0 hGram_det'
  have hDiff :
      (K * Kᵀ).toEuclideanLin (y - d) = 0 := by
    -- Subtract the two data-space equations to isolate the residual.
    rw [LinearMap.map_sub, hActual, sub_self]
  have hy_eq : y = d := by
    have hy_zero : y - d = 0 := Matrix.eq_zero_of_toEuclideanLin_eq_zero (K * Kᵀ) hData_det hDiff
    exact sub_eq_zero.mp hy_zero
  -- The discrepancy is the norm of the fitted data residual, which vanishes here.
  rw [Tikhonov.discrepancy_eq]
  simpa [y, hy_eq]

/-- For a square orthogonal factorization and positive parameter, the fitted data
are obtained by filtering in the left singular basis with coefficients `s i ^ 2 / (s i ^ 2 + α)`. -/
theorem predictedData_eq_svd_filter
    (K U V : Matrix n n ℝ) (s : n → ℝ) (d : EuclideanSpace ℝ n) (α : ℝ)
    (hα_pos : 0 < α)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    K.toEuclideanLin (Tikhonov.reconstruction K α d) =
      Matrix.toEuclideanLin
        (U * Matrix.diagonal (fun i ↦ s i ^ 2 / (s i ^ 2 + α)) * Uᵀ) d := by
  have hRep : HasReconstructionSpectralRep (Tikhonov.operator K α) U V
      (SpectralFilter.tikhonov α) s :=
    ⟨by simp [SpectralFilter.tikhonov_apply], hU, hV,
      Tikhonov.operator_eq_svdFilter K U V s α hα_pos hU hV hK⟩
  have hPred := influenceMatrix_eq_spectralRep K U V (Tikhonov.operator K α)
    (SpectralFilter.tikhonov α) s hK hRep
  rw [Tikhonov.reconstruction_eq, ← Tikhonov.operator_def,
    Matrix.toEuclideanLin_mul_apply, ← influenceMatrix_def, hPred]
  simp only [SpectralFilter.tikhonov_apply, add_comm α]

/-- For a square orthogonal factorization and positive parameter, the fitted data minus
the datum is diagonal in the left singular basis with coefficients `s i ^ 2 / (s i ^ 2 + α) - 1`. -/
theorem residual_eq_svd_filter
    (K U V : Matrix n n ℝ) (s : n → ℝ) (d : EuclideanSpace ℝ n) (α : ℝ)
    (hα_pos : 0 < α)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    K.toEuclideanLin (Tikhonov.reconstruction K α d) - d =
      Matrix.toEuclideanLin U
        (Matrix.toEuclideanLin
          (Matrix.diagonal (fun i ↦ s i ^ 2 / (s i ^ 2 + α) - 1))
          ((Uᵀ).toEuclideanLin d)) := by
  let coeff : n → ℝ := fun i ↦ s i ^ 2 / (s i ^ 2 + α)
  let u : EuclideanSpace ℝ n := (Uᵀ).toEuclideanLin d
  have hPred :
      K.toEuclideanLin (Tikhonov.reconstruction K α d) =
        Matrix.toEuclideanLin U (Matrix.toEuclideanLin (Matrix.diagonal coeff) u) := by
    -- Rewrite the predicted data once into the outer-orthogonal plus diagonal core.
    calc
      K.toEuclideanLin (Tikhonov.reconstruction K α d)
          = Matrix.toEuclideanLin (U * Matrix.diagonal coeff * Uᵀ) d := by
              simpa [coeff] using
                Tikhonov.predictedData_eq_svd_filter K U V s d α hα_pos hU hV hK
      _ = Matrix.toEuclideanLin U
            (Matrix.toEuclideanLin (Matrix.diagonal coeff * Uᵀ) d) := by
            simpa [Matrix.mul_assoc] using
              (Matrix.toEuclideanLin_mul_apply U (Matrix.diagonal coeff * Uᵀ) d).symm
      _ = Matrix.toEuclideanLin U
            (Matrix.toEuclideanLin (Matrix.diagonal coeff) u) := by
            congr 1
            simpa [u, Matrix.mul_assoc] using
              (Matrix.toEuclideanLin_mul_apply (Matrix.diagonal coeff) Uᵀ d).symm
  have hData :
      d = Matrix.toEuclideanLin U u := by
    -- Recover `d` from its left-singular coordinates using orthogonality of `U`.
    simpa [u] using (Matrix.toEuclideanLin_apply_transpose_of_orthogonal U hU d).symm
  -- Keep the subtraction under the outer orthogonal map and rewrite only the diagonal bias.
  calc
    K.toEuclideanLin (Tikhonov.reconstruction K α d) - d
        = Matrix.toEuclideanLin U (Matrix.toEuclideanLin (Matrix.diagonal coeff) u) -
            Matrix.toEuclideanLin U u := by
              rw [hPred]
              exact congrArg (fun v ↦ _ - v) hData
    _ = Matrix.toEuclideanLin U
          (Matrix.toEuclideanLin (Matrix.diagonal coeff) u - u) := by
            simpa using
              ((Matrix.toEuclideanLin U).map_sub
                (Matrix.toEuclideanLin (Matrix.diagonal coeff) u) u).symm
    _ = Matrix.toEuclideanLin U
          (Matrix.toEuclideanLin
            (Matrix.diagonal (fun i ↦ coeff i - 1))
            u) := by
              congr 1
              rw [← Matrix.diagonal_sub, Matrix.diagonal_one]
              simp only [Matrix.toEuclideanLin, map_sub, LinearMap.sub_apply,
                Matrix.toLpLin_one, LinearMap.id_apply]
    _ = Matrix.toEuclideanLin U
          (Matrix.toEuclideanLin
            (Matrix.diagonal (fun i ↦ s i ^ 2 / (s i ^ 2 + α) - 1))
            ((Uᵀ).toEuclideanLin d)) := by
              simp [coeff, u]

/-- For a square orthogonal factorization and positive parameter, the squared Tikhonov
discrepancy is the sum of squared residual coefficients weighted by the squared
coordinates of the datum in the left singular basis. -/
theorem discrepancy_sq_eq_svd_sum
    (K U V : Matrix n n ℝ) (s : n → ℝ) (d : EuclideanSpace ℝ n) (α : ℝ)
    (hα_pos : 0 < α)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    Tikhonov.discrepancy K d α ^ 2 =
      ∑ i, (1 - s i ^ 2 / (s i ^ 2 + α)) ^ 2 * (((Uᵀ).toEuclideanLin d) i) ^ 2 := by
  let bias : n → ℝ := fun i ↦ s i ^ 2 / (s i ^ 2 + α) - 1
  let u : EuclideanSpace ℝ n := (Uᵀ).toEuclideanLin d
  have hResidual :
      K.toEuclideanLin (Tikhonov.reconstruction K α d) - d =
        Matrix.toEuclideanLin U
          (Matrix.toEuclideanLin (Matrix.diagonal bias) u) := by
    -- Consume the dedicated residual bridge instead of
    -- Rebuilding the predicted-data comparison inline.
    simpa [bias, u] using
      Tikhonov.residual_eq_svd_filter K U V s d α hα_pos hU hV hK
  -- After the residual is diagonalized in the left singular basis, only the norm-square calculation remains.
  calc
    Tikhonov.discrepancy K d α ^ 2
        = ‖K.toEuclideanLin (Tikhonov.reconstruction K α d) - d‖ ^ 2 := by
            rw [Tikhonov.discrepancy_eq]
    _ = ‖Matrix.toEuclideanLin U
          (Matrix.toEuclideanLin (Matrix.diagonal bias) u)‖ ^ 2 := by
            rw [hResidual]
    _ = ‖Matrix.toEuclideanLin (Matrix.diagonal bias) u‖ ^ 2 := by
          simpa using
            Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal U hU
              (Matrix.toEuclideanLin (Matrix.diagonal bias) u)
    _ = ∑ i, (bias i) ^ 2 * (u i) ^ 2 := by
          simpa using Matrix.toEuclideanLin_diagonal_norm_sq bias u
    _ = ∑ i, (1 - s i ^ 2 / (s i ^ 2 + α)) ^ 2 * (((Uᵀ).toEuclideanLin d) i) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          change (bias i) ^ 2 * (u i) ^ 2 =
            (1 - s i ^ 2 / (s i ^ 2 + α)) ^ 2 * (((Uᵀ).toEuclideanLin d) i) ^ 2
          rw [show u i = ((Uᵀ).toEuclideanLin d) i by rfl]
          dsimp [bias]
          ring

/-- For a square orthogonal factorization with positive singular values, the squared
discrepancy expansion holds for every nonnegative parameter, including zero. -/
theorem discrepancy_sq_eq_svd_sum_of_nonneg
    (K U V : Matrix n n ℝ) (s : n → ℝ) (d : EuclideanSpace ℝ n) (α : ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_nonneg : 0 ≤ α) :
    Tikhonov.discrepancy K d α ^ 2 =
      ∑ i, (1 - s i ^ 2 / (s i ^ 2 + α)) ^ 2 * (((Uᵀ).toEuclideanLin d) i) ^ 2 := by
  rcases eq_or_lt_of_le hα_nonneg with rfl | hα_pos
  · -- At `α = 0`, both sides vanish because positive singular values force exact data fit.
    rw [Tikhonov.discrepancy_zero_eq_zero_of_svd_pos K U V s d hU hV hK hs_pos]
    have hsum :
        ∑ i, (1 - s i ^ 2 / (s i ^ 2 + 0)) ^ 2 * (((Uᵀ).toEuclideanLin d) i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      have hs_mul_ne : s i * s i ≠ 0 := mul_ne_zero (hs_pos i).ne' (hs_pos i).ne'
      field_simp [pow_two, hs_mul_ne]
      ring
    simpa using hsum.symm
  · -- On the positive branch, reuse the explicit formula already proved above.
    exact Tikhonov.discrepancy_sq_eq_svd_sum K U V s d α hα_pos hU hV hK

/-- For a square orthogonal factorization with positive singular values and nonnegative
parameter, the squared discrepancy uses the normalized residual coefficients `α / (s i ^ 2 + α)`. -/
theorem discrepancy_sq_eq_normalized_svd_sum
    (K U V : Matrix n n ℝ) (s : n → ℝ) (d : EuclideanSpace ℝ n) (α : ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hα_nonneg : 0 ≤ α) :
    Tikhonov.discrepancy K d α ^ 2 =
      ∑ i, (α / (s i ^ 2 + α)) ^ 2 * (((Uᵀ).toEuclideanLin d) i) ^ 2 := by
  -- Rewrite the closed-form discrepancy once into the normalized scalar coefficient.
  rw [Tikhonov.discrepancy_sq_eq_svd_sum_of_nonneg K U V s d α hU hV hK hs_pos hα_nonneg]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hden_pos : 0 < s i ^ 2 + α := by
    have hs_sq_pos : 0 < s i ^ 2 := by
      nlinarith [hs_pos i]
    nlinarith
  have hcoeff :
      1 - s i ^ 2 / (s i ^ 2 + α) = α / (s i ^ 2 + α) := by
    field_simp [hden_pos.ne']
    ring
  rw [hcoeff]

/-- A nonzero Euclidean vector has a nonzero coordinate. -/
private theorem exists_ne_zero_coord_of_ne_zero
    [indexNonempty : Nonempty n] {u : EuclideanSpace ℝ n} (hu_ne : u ≠ 0) :
    ∃ i, u i ≠ 0 := by
  -- Contraposing turns the goal into extensional equality with the zero vector.
  by_contra hcoord
  apply hu_ne
  ext i
  by_contra hi
  exact hcoord ⟨i, hi⟩

/-- For `c > 0`, the squared normalized coefficient `(α / (c + α)) ^ 2` is strictly
increasing for nonnegative `α`. -/
private theorem scalarResidualCoeff_sq_strictMonoOn
    {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun α : ℝ ↦ (α / (c + α)) ^ 2) (Set.Ici 0) := by
  intro x hx y hy hxy
  -- First compare the unsquared normalized coefficients by cross-multiplication.
  have hx_nonneg : 0 ≤ x := hx
  have hy_nonneg : 0 ≤ y := hy
  have hcx : 0 < c + x := by nlinarith
  have hcy : 0 < c + y := by nlinarith
  have hratio : x / (c + x) < y / (c + y) := by
    refine (div_lt_div_iff₀ hcx hcy).2 ?_
    nlinarith [mul_lt_mul_of_pos_left hxy hc]
  -- Both coefficients are nonnegative on `Set.Ici 0`, so squaring preserves strict order.
  have hx_ratio_nonneg : 0 ≤ x / (c + x) := div_nonneg hx_nonneg hcx.le
  have hy_ratio_nonneg : 0 ≤ y / (c + y) := div_nonneg hy_nonneg hcy.le
  exact (sq_lt_sq₀ hx_ratio_nonneg hy_ratio_nonneg).2 hratio

/-- Positive singular values and one nonzero coordinate make the normalized squared
discrepancy sum strictly increasing on the nonnegative half-line. -/
private theorem normalizedDiscrepancySq_strictMonoOn_of_nonzeroCoord
    [indexNonempty : Nonempty n] (s : n → ℝ) (u : EuclideanSpace ℝ n) (i0 : n)
    (hs_pos : ∀ i, 0 < s i) (hu : u i0 ≠ 0) :
    StrictMonoOn
      (fun α : ℝ ↦ ∑ i, (α / (s i ^ 2 + α)) ^ 2 * (u i) ^ 2)
      (Set.Ici 0) := by
  intro x hx y hy hxy
  -- Sum the coordinatewise monotone estimates, then use the witness coordinate for strictness.
  have hle :
      ∀ i ∈ (Finset.univ : Finset n),
        (x / (s i ^ 2 + x)) ^ 2 * (u i) ^ 2 ≤
          (y / (s i ^ 2 + y)) ^ 2 * (u i) ^ 2 := by
    intro i hi
    have hs_sq_pos : 0 < s i ^ 2 := by
      nlinarith [hs_pos i]
    have hcoeff :
        (x / (s i ^ 2 + x)) ^ 2 < (y / (s i ^ 2 + y)) ^ 2 :=
      Tikhonov.scalarResidualCoeff_sq_strictMonoOn (c := s i ^ 2) hs_sq_pos hx hy hxy
    exact mul_le_mul_of_nonneg_right (le_of_lt hcoeff) (sq_nonneg (u i))
  have hlt :
      ∃ i ∈ (Finset.univ : Finset n),
        (x / (s i ^ 2 + x)) ^ 2 * (u i) ^ 2 <
          (y / (s i ^ 2 + y)) ^ 2 * (u i) ^ 2 := by
    refine ⟨i0, Finset.mem_univ _, ?_⟩
    have hs_sq_pos : 0 < s i0 ^ 2 := by
      nlinarith [hs_pos i0]
    have hcoeff :
        (x / (s i0 ^ 2 + x)) ^ 2 < (y / (s i0 ^ 2 + y)) ^ 2 :=
      Tikhonov.scalarResidualCoeff_sq_strictMonoOn (c := s i0 ^ 2) hs_sq_pos hx hy hxy
    have hweight : 0 < (u i0) ^ 2 := sq_pos_of_ne_zero hu
    exact mul_lt_mul_of_pos_right hcoeff hweight
  exact Finset.sum_lt_sum hle hlt

/-- For positive singular values, the normalized squared discrepancy sum converges
along natural parameters to the sum of the squared coordinates. -/
private theorem normalizedDiscrepancySq_natCast_tendsto_coordNormSq
    (s : n → ℝ) (u : EuclideanSpace ℝ n) (hs_pos : ∀ i, 0 < s i) :
    Tendsto
      (fun k : ℕ ↦ ∑ i, (((k : ℝ) / (s i ^ 2 + k)) ^ 2) * (u i) ^ 2)
      atTop
      (𝓝 (∑ i, (u i) ^ 2)) := by
  refine tendsto_finsetSum Finset.univ ?_
  intro i _
  have hratio :
      Tendsto (fun k : ℕ ↦ (k : ℝ) / (s i ^ 2 + k)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_comm (s i ^ 2)] using tendsto_natCast_div_add_atTop (s i ^ 2)
  simpa using (hratio.pow 2).mul (tendsto_const_nhds (x := (u i) ^ 2))

/-- For a square orthogonal factorization with positive singular values, every noise
level `0 ≤ δ < ‖d‖` is attained by exactly one nonnegative Tikhonov parameter. -/
theorem existsUnique_discrepancy_eq
    (K U V : Matrix n n ℝ) (s : n → ℝ) (d : EuclideanSpace ℝ n) {δ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hs_pos : ∀ i, 0 < s i)
    (hδ_nonneg : 0 ≤ δ)
    (hδ_lt : δ < ‖d‖) :
    ∃! α : ℝ, α ∈ Set.Ici 0 ∧ Tikhonov.discrepancy K d α = δ := by
  classical
  let u : EuclideanSpace ℝ n := (Uᵀ).toEuclideanLin d
  let F : ℝ → ℝ := fun α ↦
    ∑ i, (α / (s i ^ 2 + α)) ^ 2 * (u i) ^ 2
  -- Stay in the normalized scalar model and avoid reopening matrix transport.
  have hF_eq :
      ∀ {α : ℝ}, 0 ≤ α → Tikhonov.discrepancy K d α ^ 2 = F α := by
    intro α hα_nonneg
    simpa [F, u] using
      Tikhonov.discrepancy_sq_eq_normalized_svd_sum K U V s d α hU hV hK hs_pos hα_nonneg
  have hd_ne : d ≠ 0 := by
    -- The noise-level hypothesis excludes the zero-data case.
    intro hd_zero
    have hδ_neg : δ < 0 := by simpa [hd_zero] using hδ_lt
    exact (not_lt_of_ge hδ_nonneg hδ_neg).elim
  have hu_ne : u ≠ 0 := by
    -- Orthogonality transports nonzeroness between `d` and its left-singular coordinates.
    intro hu_zero
    apply hd_ne
    calc
      d = Matrix.toEuclideanLin U u := by
        simpa [u] using
          (Matrix.toEuclideanLin_apply_transpose_of_orthogonal U hU d).symm
      _ = 0 := by simp [hu_zero]
  have hNonempty : Nonempty n := by
    by_contra h
    apply hu_ne
    ext i
    exact (h ⟨i⟩).elim
  obtain ⟨i0, hu0⟩ := exists_ne_zero_coord_of_ne_zero (indexNonempty := hNonempty) hu_ne
  have hF_strict : StrictMonoOn F (Set.Ici 0) := by
    -- One nonzero coordinate gives a strict witness for the finite sum.
    simpa [F] using
      normalizedDiscrepancySq_strictMonoOn_of_nonzeroCoord
        (indexNonempty := ⟨i0⟩) s u i0 hs_pos hu0
  have hcoord_norm :
      ∑ i, (u i) ^ 2 = ‖d‖ ^ 2 := by
    -- Orthogonality preserves the Euclidean norm square in the singular basis.
    have hUt : Uᵀ ∈ Matrix.orthogonalGroup n ℝ :=
      Matrix.transpose_mem_orthogonalGroup U hU
    calc
      ∑ i, (u i) ^ 2 = ‖u‖ ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq u]
      _ = ‖d‖ ^ 2 := by
        simpa [u] using
          Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal Uᵀ hUt d
  have hF_limit_coord :
      Tendsto (fun k : ℕ ↦ F k) atTop (𝓝 (∑ i, (u i) ^ 2)) := by
    simpa [F] using Tikhonov.normalizedDiscrepancySq_natCast_tendsto_coordNormSq s u hs_pos
  have hF_limit :
      Tendsto (fun k : ℕ ↦ F k) atTop (𝓝 (‖d‖ ^ 2)) := by
    simpa [hcoord_norm] using hF_limit_coord
  have hδ_sq_lt : δ ^ 2 < ‖d‖ ^ 2 := by
    exact (sq_lt_sq₀ hδ_nonneg (norm_nonneg d)).2 hδ_lt
  have hEventually : ∀ᶠ k : ℕ in atTop, δ ^ 2 < F k := by
    simpa [Set.mem_Ioi] using hF_limit.eventually (Ioi_mem_nhds hδ_sq_lt)
  rcases eventually_atTop.1 hEventually with ⟨N, hN⟩
  have hFN : δ ^ 2 < F N := hN N le_rfl
  have hcontTerm :
      ∀ i : n,
        ContinuousOn
          (fun α : ℝ ↦ (α / (s i ^ 2 + α)) ^ 2 * (u i) ^ 2)
          (Set.Icc (0 : ℝ) (N : ℝ)) := by
    intro i
    -- Each scalar summand is continuous because its denominator stays positive on the interval.
    have hden :
        ∀ α ∈ Set.Icc (0 : ℝ) (N : ℝ), s i ^ 2 + α ≠ 0 := by
      intro α hα
      have hα_nonneg : 0 ≤ α := hα.1
      have hs_sq_pos : 0 < s i ^ 2 := by
        nlinarith [hs_pos i]
      have : 0 < s i ^ 2 + α := by
        nlinarith
      exact this.ne'
    have hratio :
        ContinuousOn (fun α : ℝ ↦ α / (s i ^ 2 + α)) (Set.Icc (0 : ℝ) (N : ℝ)) := by
      exact continuousOn_id.div (continuousOn_const.add continuousOn_id) hden
    exact (hratio.pow 2).mul continuousOn_const
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (N : ℝ)) := by
    -- The full scalar model is a finite sum of continuous summands.
    refine continuousOn_finsetSum Finset.univ ?_
    intro i hi
    simpa [F] using hcontTerm i
  have h0N : (0 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.zero_le N
  have hF_zero : F 0 = 0 := by
    simp [F]
  have hδ_mem : δ ^ 2 ∈ Set.Icc (F 0) (F N) := by
    rw [hF_zero]
    constructor
    · nlinarith [hδ_nonneg]
    · exact le_of_lt hFN
  have hImage : δ ^ 2 ∈ F '' Set.Icc (0 : ℝ) (N : ℝ) := by
    exact (intermediate_value_Icc (a := (0 : ℝ)) (b := (N : ℝ)) h0N hF_cont) hδ_mem
  rcases hImage with ⟨α, hαIcc, hFα⟩
  have hα_mem : α ∈ Set.Ici 0 := hαIcc.1
  refine ⟨α, ?_, ?_⟩
  · constructor
    · exact hα_mem
    · -- Unsquare only once, after the scalar-model existence step is finished.
      have hdisc_sq : Tikhonov.discrepancy K d α ^ 2 = δ ^ 2 := by
        rw [hF_eq hα_mem, hFα]
      have hdisc_nonneg : 0 ≤ Tikhonov.discrepancy K d α := by
        rw [Tikhonov.discrepancy_eq]
        exact norm_nonneg _
      nlinarith
  · intro β hβ
    rcases hβ with ⟨hβ_mem, hβ_disc⟩
    -- Uniqueness stays in the squared scalar model, so no second unsquaring step is needed.
    have hβF : F β = δ ^ 2 := by
      calc
        F β = Tikhonov.discrepancy K d β ^ 2 := by
          symm
          exact hF_eq hβ_mem
        _ = δ ^ 2 := by rw [hβ_disc]
    exact hF_strict.injOn hβ_mem hα_mem (by rw [hβF, hFα])

/-- At the selected discrepancy parameter, the reconstruction norm is at most that
of any reference vector whose residual norm equals the prescribed noise level. -/
theorem norm_reconstruction_le_of_discrepancyParam
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (fTrue : EuclideanSpace ℝ n)
    {δ : ℝ}
    (h_existsUnique : ∃! α : ℝ, α ∈ Set.Ici 0 ∧ Tikhonov.discrepancy K d α = δ)
    (h_data : ‖K.toEuclideanLin fTrue - d‖ = δ) :
    ‖Tikhonov.reconstruction K (Tikhonov.discrepancyParam K d δ h_existsUnique) d‖ ≤
      ‖fTrue‖ := by
  let αStar := Tikhonov.discrepancyParam K d δ h_existsUnique
  have hspec := Tikhonov.discrepancyParam_spec K d δ h_existsUnique
  have hα_nonneg : 0 ≤ αStar := hspec.1
  rcases eq_or_lt_of_le hα_nonneg with hα_zero | hα_pos
  · have hα_zero' : αStar = 0 := hα_zero.symm
    let r0 := Tikhonov.reconstruction K 0 d
    -- In the zero-parameter branch, either the Gramian is singular and the reconstruction is zero,
    -- Or it is invertible and equal residuals force `r0 = fTrue`.
    have hr0_data : ‖K.toEuclideanLin r0 - d‖ = δ := by
      simpa [αStar, hα_zero', r0, Tikhonov.discrepancy_eq] using hspec.2
    by_cases hGram : IsUnit ((Kᵀ * K).det)
    · have hA_det : IsUnit ((Kᵀ * K + (0 : ℝ) • (1 : Matrix n n ℝ)).det) := by
        simpa using hGram
      have hgap0 := Tikhonov.objective_gap_eq_reconstruction K d 0 hA_det fTrue
      have hobjSq : Matrix.tikhonovObjective K d 0 fTrue =
          Matrix.tikhonovObjective K d 0 r0 := by
        simp [Matrix.tikhonovObjective_def, hr0_data, h_data]
      have hresSq : ‖K.toEuclideanLin (fTrue - r0)‖ ^ 2 = 0 := by
        nlinarith [hgap0, hobjSq]
      have hKerNorm : ‖K.toEuclideanLin (fTrue - r0)‖ = 0 := sq_eq_zero_iff.mp hresSq
      have hKer : K.toEuclideanLin (fTrue - r0) = 0 := norm_eq_zero.mp hKerNorm
      have hGramKer : (Kᵀ * K).toEuclideanLin (fTrue - r0) = 0 := by
        rw [show (Kᵀ * K).toEuclideanLin (fTrue - r0) =
            (Kᵀ).toEuclideanLin (K.toEuclideanLin (fTrue - r0)) by
          simpa using (Matrix.toEuclideanLin_mul_apply (Kᵀ) K (fTrue - r0)).symm]
        simp [hKer]
      have hEq : fTrue - r0 = 0 := Matrix.eq_zero_of_toEuclideanLin_eq_zero (Kᵀ * K) hGram hGramKer
      have hrEq : r0 = fTrue := (sub_eq_zero.mp hEq).symm
      change ‖Tikhonov.reconstruction K αStar d‖ ≤ ‖fTrue‖
      rw [hα_zero']
      exact le_of_eq (congrArg norm hrEq)
    · simpa [αStar, hα_zero', Tikhonov.reconstruction_zero_of_not_isUnit_gramian K d hGram]
  · let r := Tikhonov.reconstruction K αStar d
    -- For positive parameter, compare objective values at the minimizer and at `fTrue`.
    have hr_data : ‖K.toEuclideanLin r - d‖ = δ := by
      simpa [αStar, r, Tikhonov.discrepancy_eq] using hspec.2
    have hmin : Matrix.IsTikhonovMinimizer K d αStar r := by
      simpa [αStar, r] using Tikhonov.reconstruction_isMinimizer K d αStar hα_pos
    rw [Matrix.isTikhonovMinimizer_iff, isMinOn_univ_iff] at hmin
    have hobj := hmin fTrue
    have hobj' : δ ^ 2 + αStar * ‖r‖ ^ 2 ≤ δ ^ 2 + αStar * ‖fTrue‖ ^ 2 := by
      simpa [Matrix.tikhonovObjective_def, hr_data, h_data, αStar, r] using hobj
    have hsquare : ‖r‖ ^ 2 ≤ ‖fTrue‖ ^ 2 :=
      le_of_mul_le_mul_left (le_of_add_le_add_left hobj') hα_pos
    have hnorm : ‖r‖ ≤ ‖fTrue‖ := by
      nlinarith [hsquare, norm_nonneg r, norm_nonneg fTrue]
    simpa [αStar, r] using hnorm

/-- If the reference vector is `Kᵀ z` and its residual norm equals the prescribed
noise level `δ`, the squared error at the selected discrepancy parameter is at most
`4 * δ * ‖z‖`. -/
theorem norm_sub_sq_le_of_sourceCondition
    (K : Matrix m n ℝ) (d : EuclideanSpace ℝ m)
    (fTrue : EuclideanSpace ℝ n) (z : EuclideanSpace ℝ m) {δ : ℝ}
    (h_existsUnique : ∃! α : ℝ, α ∈ Set.Ici 0 ∧ Tikhonov.discrepancy K d α = δ)
    (h_data : ‖K.toEuclideanLin fTrue - d‖ = δ)
    (h_source : fTrue = (Kᵀ).toEuclideanLin z) :
    ‖Tikhonov.reconstruction K (Tikhonov.discrepancyParam K d δ h_existsUnique) d - fTrue‖ ^ 2 ≤
      4 * δ * ‖z‖ := by
  let αStar := Tikhonov.discrepancyParam K d δ h_existsUnique
  let r := Tikhonov.reconstruction K αStar d
  have hspec := Tikhonov.discrepancyParam_spec K d δ h_existsUnique
  have hr_data : ‖K.toEuclideanLin r - d‖ = δ := by
    simpa [αStar, r, Tikhonov.discrepancy_eq] using hspec.2
  have hδ_nonneg : 0 ≤ δ := by
    rw [← h_data]
    exact norm_nonneg _
  -- First convert the reconstruction norm bound into a square bound.
  have hnorm_le : ‖r‖ ≤ ‖fTrue‖ := by
    simpa [αStar, r] using
      Tikhonov.norm_reconstruction_le_of_discrepancyParam K d fTrue h_existsUnique h_data
  have hnorm_sq : ‖r‖ ^ 2 ≤ ‖fTrue‖ ^ 2 := by
    nlinarith [hnorm_le, norm_nonneg r, norm_nonneg fTrue]
  -- Rewrite the source condition through the adjoint so the residual lives in data space.
  have hAdj : LinearMap.adjoint K.toEuclideanLin = (Kᵀ).toEuclideanLin := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint K).symm
  have hsource_inner :
      inner ℝ (fTrue - r) fTrue = inner ℝ (K.toEuclideanLin (fTrue - r)) z := by
    rw [h_source, ← hAdj, LinearMap.adjoint_inner_right]
  have hsplit :
      K.toEuclideanLin (fTrue - r) = (K.toEuclideanLin fTrue - d) + (d - K.toEuclideanLin r) := by
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  -- Bound the two residual pairings separately by Cauchy--Schwarz.
  have hinner_bound : inner ℝ (K.toEuclideanLin (fTrue - r)) z ≤ 2 * δ * ‖z‖ := by
    rw [hsplit, inner_add_left]
    have h₁ := real_inner_le_norm (K.toEuclideanLin fTrue - d) z
    have h₂ := real_inner_le_norm (d - K.toEuclideanLin r) z
    have hr_rev : ‖d - K.toEuclideanLin r‖ = δ := by
      simpa [norm_sub_rev] using hr_data
    calc
      inner ℝ (K.toEuclideanLin fTrue - d) z + inner ℝ (d - K.toEuclideanLin r) z
          ≤ ‖K.toEuclideanLin fTrue - d‖ * ‖z‖ + ‖d - K.toEuclideanLin r‖ * ‖z‖ := by
            nlinarith [h₁, h₂]
      _ = 2 * δ * ‖z‖ := by
            rw [h_data, hr_rev]
            ring
  calc
    ‖r - fTrue‖ ^ 2 = ‖r‖ ^ 2 - 2 * inner ℝ r fTrue + ‖fTrue‖ ^ 2 := by
      rw [norm_sub_sq_real]
    _ ≤ 2 * ‖fTrue‖ ^ 2 - 2 * inner ℝ r fTrue := by
      nlinarith
    _ = 2 * inner ℝ (fTrue - r) fTrue := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    _ = 2 * inner ℝ (K.toEuclideanLin (fTrue - r)) z := by
      rw [hsource_inner]
    _ ≤ 4 * δ * ‖z‖ := by
      nlinarith [hinner_bound, hδ_nonneg, norm_nonneg z]

end Tikhonov
