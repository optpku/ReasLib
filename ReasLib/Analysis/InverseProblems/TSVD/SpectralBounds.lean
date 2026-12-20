/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.FilterSeries.Basic
public import ReasLib.Analysis.InverseProblems.SpectralFilter

/-!
# Spectral bounds for truncated singular value decomposition

The TSVD filter gives a squared reconstruction norm bound at a positive cutoff.
For an adjoint source, the squared bias is bounded by the cutoff times the squared source norm.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Topology

namespace TsvdEstimation

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace H] [CompleteSpace F] in
private lemma norm_sq_of_hasSum_le {ι : Type*} {v : ι → H} {u : ι → F}
    (hv : Orthonormal ℝ v) (hu : Orthonormal ℝ u) (a : ι → ℝ) (z : F)
    {C : ℝ} (hC : 0 ≤ C) (hcoeff : ∀ j, a j ^ 2 ≤ C * (inner ℝ (u j) z) ^ 2)
    {x : H} (hsum : HasSum (fun j ↦ a j • v j) x) : ‖x‖ ^ 2 ≤ C * ‖z‖ ^ 2 := by
  have hfinite : ∀ s : Finset ι, ‖∑ j ∈ s, a j • v j‖ ^ 2 ≤ C * ‖z‖ ^ 2 := by
    intro s
    calc
      _ = ∑ j ∈ s, a j ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hv.inner_sum]
        simp [pow_two]
      _ ≤ ∑ j ∈ s, C * (inner ℝ (u j) z) ^ 2 := Finset.sum_le_sum (fun j _ ↦ hcoeff j)
      _ = C * ∑ j ∈ s, (inner ℝ (u j) z) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ C * ‖z‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hC
        simpa only [Real.norm_eq_abs, sq_abs] using hu.sum_inner_products_le z (s := s)
  exact le_of_tendsto (hsum.norm.pow 2) (Filter.Eventually.of_forall hfinite)

/-- For a reconstruction `R` represented by the TSVD filter of `S` at a positive
cutoff `α`, the squared norm of `R g` is at most `‖g‖ ^ 2 / α`. -/
theorem tsvd_reconstruction_norm_sq_le {K : H →L[ℝ] F} (S : ContinuousLinearMap.SingularSystem K)
    {α : ℝ} (hα : 0 < α) {R : F →L[ℝ] H}
    (hR : S.HasFilterRepresentation (SpectralFilter.tsvd α) R) (g : F) :
    ‖R g‖ ^ 2 ≤ ‖g‖ ^ 2 / α := by
  have hv : Orthonormal ℝ (fun j ↦ (S.rightBasis j : H)) :=
    S.rightBasis.orthonormal.comp_linearIsometry K.kerᗮ.subtypeₗᵢ
  have hu : Orthonormal ℝ (fun j ↦ (S.leftBasis j : F)) :=
    S.leftBasis.orthonormal.comp_linearIsometry K.range.topologicalClosure.subtypeₗᵢ
  have hc : ∀ j : S.Index,
      ((SpectralFilter.tsvd α (S.singularValue j ^ 2) / S.singularValue j) *
        inner ℝ (S.leftBasis j : F) g) ^ 2 ≤ (1 / α) * (inner ℝ (S.leftBasis j : F) g) ^ 2 := by
    intro j
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (SpectralFilter.tsvd_inverse_coeff_sq_le hα (S.singularValue_pos j)) (sq_nonneg _)
  have hsum := (hR.hasSum g).congr_fun (S.filterSeries_apply _ g)
  simpa only [one_div_mul_eq_div] using
    norm_sq_of_hasSum_le hv hu _ g (by positivity : 0 ≤ 1 / α) hc hsum

/-- For a reconstruction `R` represented by the TSVD filter of `S` at a positive
cutoff `α`, the adjoint source `K.adjoint z` has squared bias at most `α * ‖z‖ ^ 2`. -/
theorem tsvd_adjoint_bias_norm_sq_le {K : H →L[ℝ] F} (S : ContinuousLinearMap.SingularSystem K)
    {α : ℝ} (hα : 0 < α) {R : F →L[ℝ] H}
    (hR : S.HasFilterRepresentation (SpectralFilter.tsvd α) R) (z : F) :
    ‖R (K (K.adjoint z)) - K.adjoint z‖ ^ 2 ≤ α * ‖z‖ ^ 2 := by
  have hmem : K.adjoint z ∈ K.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    change K y = 0 at hy
    rw [K.adjoint_inner_right, hy]
    simp
  let f : K.kerᗮ := ⟨K.adjoint z, hmem⟩
  have hcoeff (j : S.Index) : S.rightBasis.repr f j =
      S.singularValue j * inner ℝ (S.leftBasis j : F) z := by
    rw [HilbertBasis.repr_apply_apply]
    change inner ℝ (S.rightBasis j : H) (K.adjoint z) = _
    rw [K.adjoint_inner_right, S.map_right, real_inner_smul_left]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hmapcoeff (j : S.Index) : inner ℝ (S.leftBasis j : F) (K (K.adjoint z)) =
      S.singularValue j ^ 2 * inner ℝ (S.leftBasis j : F) z := by
    rw [← K.adjoint_inner_left, S.adjoint_map_left, real_inner_smul_left]
    have := hcoeff j
    rw [HilbertBasis.repr_apply_apply] at this
    change inner ℝ (S.rightBasis j : H) (K.adjoint z) = _ at this
    rw [this]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hsf : HasSum (fun j ↦ S.rightBasis.repr f j • (S.rightBasis j : H)) (K.adjoint z) := by
    simpa using (S.rightBasis.hasSum_repr f).mapL K.kerᗮ.subtypeL
  let a : S.Index → ℝ := fun j ↦
    (SpectralFilter.tsvd α (S.singularValue j ^ 2) - 1) * S.singularValue j *
      inner ℝ (S.leftBasis j : F) z
  have hsum : HasSum (fun j ↦ a j • (S.rightBasis j : H))
      (R (K (K.adjoint z)) - K.adjoint z) := by
    refine HasSum.congr_fun ((hR.hasSum _).sub hsf) ?_
    intro j
    rw [S.filterSeries_apply, ← sub_smul, hmapcoeff, hcoeff]
    congr 1
    dsimp [a]
    field_simp [(S.singularValue_pos j).ne']
  have ha : ∀ j, a j ^ 2 ≤ α * (inner ℝ (S.leftBasis j : F) z) ^ 2 := by
    intro j
    dsimp [a]
    simp only [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (SpectralFilter.tsvd_bias_coeff_sq_le hα (S.singularValue_pos j)) (sq_nonneg _)
  exact norm_sq_of_hasSum_le
    (S.rightBasis.orthonormal.comp_linearIsometry K.kerᗮ.subtypeₗᵢ)
    (S.leftBasis.orthonormal.comp_linearIsometry K.range.topologicalClosure.subtypeₗᵢ)
    a z hα.le ha hsum

end TsvdEstimation
