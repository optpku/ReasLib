/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.FrobeniusOperatorNorm
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frobenius bounds for rank-one corrections

The Frobenius norm of an outer product is the product of the Euclidean
norms of its factors. Right multiplication by a scaled rank-one projector
complement gives an exact squared-norm formula in terms of the matrix
action on the projector direction. When the scale is close to the squared
norm of that direction, the formula yields a contraction estimate. A mixed
outer product adds an error controlled by the relative difference between
its two vectors.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 5.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Matrix

variable {m n : ℕ}

/-- For `β ∈ [0, 1 / 3]`, the rank-one contraction coefficient
`(1 - 2 * β) / (1 - β ^ 2)` belongs to `[3 / 8, 1]`. -/
theorem rank_one_contraction_coefficient_mem_Icc
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    (1 - 2 * β) / (1 - β ^ 2) ∈ Set.Icc (3 / 8 : ℝ) 1 := by
  rcases hβ with ⟨hβ0, hβ13⟩
  have hden_pos : 0 < 1 - β ^ 2 := by
    nlinarith only [mul_nonneg hβ0 (show 0 ≤ 1 / 3 - β by linarith), hβ13]
  constructor
  · -- The lower endpoint `3 / 8` is the worst case over `β ∈ [0, 1 / 3]`.
    refine (le_div_iff₀ hden_pos).2 ?_
    have hfactor := mul_nonneg (show 0 ≤ 1 - 3 * β by linarith)
      (show 0 ≤ 5 - β by linarith)
    nlinarith only [hfactor]
  · -- The upper endpoint `1` follows because `β^2 ≤ 2β` on `β ≥ 0`.
    refine (div_le_iff₀ hden_pos).2 ?_
    have hfactor := mul_nonneg hβ0 (show 0 ≤ 2 - β by linarith)
    nlinarith only [hfactor]

/-- The Frobenius norm of the outer product `u vᵀ` is the product
of the Euclidean norms of `u` and `v`. -/
lemma frobenius_norm_vecMulVec_eq
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.vecMulVec u v‖ = ‖u‖ * ‖v‖ := by
  have hsq :
      ‖Matrix.vecMulVec u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    -- Square the Frobenius norm and expand the rank-one entries row-by-row.
    calc
      ‖Matrix.vecMulVec u v‖ ^ 2
        = ∑ i, ∑ j, ‖Matrix.vecMulVec u v i j‖ ^ 2 := by
            rw [frobenius_norm_eq_sqrt_sum_sq, Real.sq_sqrt (by positivity)]
            simp only [Real.norm_eq_abs, sq_abs]
      _ = ∑ i, ∑ j, (‖u i‖ * ‖v j‖) ^ 2 := by
            simp_rw [Matrix.vecMulVec_apply, norm_mul]
      _ = ∑ i, ∑ j, ‖u i‖ ^ 2 * ‖v j‖ ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            refine Finset.sum_congr rfl ?_
            intro j hj
            ring
      _ = (∑ i, ‖u i‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := by
            rw [← Finset.sum_mul_sum]
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
            rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
      _ = (‖u‖ * ‖v‖) ^ 2 := by ring
  -- Recover the unsquared identity by taking square roots of both nonnegative sides.
  calc
    ‖Matrix.vecMulVec u v‖ = Real.sqrt (‖Matrix.vecMulVec u v‖ ^ 2) := by
      rw [Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt ((‖u‖ * ‖v‖) ^ 2) := by rw [hsq]
    _ = ‖u‖ * ‖v‖ := by
      rw [Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]

/-- Right multiplication of `E` by `I - ρ⁻¹ uuᵀ` subtracts the rank-one
matrix `ρ⁻¹ (E u) uᵀ` from `E`. -/
lemma mul_one_sub_inv_smul_vecMulVec_self
    (E : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    E * (1 - ρ⁻¹ • Matrix.vecMulVec u u) =
      E - ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) u := by
  -- Distribute the product and collapse the rank-one factor with `mul_vecMulVec`.
  calc
    E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)
      = E * 1 - E * (ρ⁻¹ • Matrix.vecMulVec u u) := by
          rw [Matrix.mul_sub]
    _ = E - ρ⁻¹ • (E * Matrix.vecMulVec u u) := by
          rw [Matrix.mul_one, Matrix.mul_smul]
    _ = E - ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) u := by
          congr 1
          ext i j
          simp [Matrix.mul_vecMulVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- The squared Euclidean norm of a column after subtracting `c • z`
expands into the original column square, the cross term, and the correction square. -/
private lemma frobenius_column_sub_sq
    (E : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) (c : ℝ) :
    l2Norm (fun i : Fin n => E i j - c * z i) ^ 2 =
      l2Norm (E.col j) ^ 2 - 2 * (c * dotProduct (E.col j) z.ofLp) + ‖c • z‖ ^ 2 := by
  -- Convert the column identity to the Euclidean `WithLp 2` model once, then apply the
  -- standard norm-square expansion there.
  have hsub :
      WithLp.toLp (2 : ENNReal) (fun i : Fin n => E i j - c * z i) =
        WithLp.toLp (2 : ENNReal) (E.col j) - c • z := rfl
  have hsq := norm_sub_sq_real (WithLp.toLp (2 : ENNReal) (E.col j)) (c • z)
  have hinner : inner ℝ (WithLp.toLp (2 : ENNReal) (E.col j)) (c • z) =
      E.col j ⬝ᵥ (c • z).ofLp := by
    exact EuclideanSpace.inner_toEuclidean_eq_dotProduct (E.col j) (c • z).ofLp
  rw [← hsub, hinner] at hsq
  simpa [l2Norm, lpNorm, Matrix.col, dotProduct, Finset.mul_sum, Finset.sum_mul,
    sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hsq

/-- The squared Frobenius norm after right multiplication by `I - ρ⁻¹ uuᵀ`
equals the original square plus `((-2 * ρ + ‖u‖ ^ 2) / ρ ^ 2) * ‖E u‖ ^ 2`,
using total division for every real `ρ`. -/
lemma frobenius_norm_right_mul_rank_one_sq
    (E : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)‖ ^ 2 =
      ‖E‖ ^ 2 + ((-2 * ρ + ‖u‖ ^ 2) / ρ ^ 2) * ‖E.toEuclideanLin u‖ ^ 2 := by
  by_cases hρ : ρ = 0
  · -- The singular scalar case collapses immediately because the inverse coefficient is `0`.
    simp [hρ]
  · set z : EuclideanSpace ℝ (Fin n) := E.toEuclideanLin u
    have hproj := mul_one_sub_inv_smul_vecMulVec_self E u ρ
    have hcolsq :
        ∀ j : Fin n,
          l2Norm ((E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)).col j) ^ 2 =
            l2Norm (E.col j) ^ 2 - 2 * (ρ⁻¹ * u j * dotProduct (E.col j) z.ofLp) +
              (ρ⁻¹ * u j) ^ 2 * ‖z‖ ^ 2 := by
      intro j
      -- Rewrite the `j`th column into the source rank-one correction shape and expand it.
      have hcol :
          (E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)).col j =
            fun i : Fin n => E i j - (ρ⁻¹ * u j) * z i := by
        ext i
        rw [hproj]
        simp [Matrix.col, Matrix.vecMulVec_apply, z, mul_comm, mul_left_comm, mul_assoc]
      rw [hcol]
      have hsq := frobenius_column_sub_sq E z j (ρ⁻¹ * u j)
      have hz :
          ‖(ρ⁻¹ * u j) • z‖ ^ 2 = (ρ⁻¹ * u j) ^ 2 * ‖z‖ ^ 2 := by
        rw [norm_smul]
        calc
          (‖ρ⁻¹ * u j‖ * ‖z‖) ^ 2 = ‖ρ⁻¹ * u j‖ ^ 2 * ‖z‖ ^ 2 := by ring
          _ = (ρ⁻¹ * u j) ^ 2 * ‖z‖ ^ 2 := by
            rw [show ‖ρ⁻¹ * u j‖ ^ 2 = (ρ⁻¹ * u j) ^ 2 by
              simpa [Real.norm_eq_abs, pow_two] using (sq_abs (ρ⁻¹ * u j))]
      simpa [hz] using hsq
    have hnorm_proj :
        ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)‖ ^ 2 =
          ∑ j : Fin n, l2Norm ((E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)).col j) ^ 2 := by
      simpa using
        (Matrix.frobenius_norm_sq_eq_sum_col_l2_sq
          (E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)))
    have hnorm_E : ∑ j : Fin n, l2Norm (E.col j) ^ 2 = ‖E‖ ^ 2 := by
      simpa using (Matrix.frobenius_norm_sq_eq_sum_col_l2_sq E).symm
    rw [hnorm_proj]
    have hsum_cols :
        ∑ j : Fin n, l2Norm ((E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)).col j) ^ 2 =
          ∑ j : Fin n, (l2Norm (E.col j) ^ 2 - 2 * (ρ⁻¹ * u j * dotProduct (E.col j) z.ofLp) +
            (ρ⁻¹ * u j) ^ 2 * ‖z‖ ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact hcolsq j
    rw [hsum_cols]
    have hdotself : dotProduct z.ofLp z.ofLp = ‖z‖ ^ 2 := by
      -- Collapse the dot product of `z` with itself to the Euclidean norm square.
      calc
        dotProduct z.ofLp z.ofLp = ∑ i : Fin n, z.ofLp i * z.ofLp i := rfl
        _ = ∑ i : Fin n, z.ofLp i ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
        _ = ‖z‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq z).symm
    have hcross :
        ∑ j : Fin n, ρ⁻¹ * u j * dotProduct (E.col j) z.ofLp = ρ⁻¹ * ‖z‖ ^ 2 := by
      -- Repackage the summed cross term as a matrix-vector pairing and then evaluate it on `z = E u`.
      calc
        ∑ j : Fin n, ρ⁻¹ * u j * dotProduct (E.col j) z.ofLp
            = ρ⁻¹ * ∑ j : Fin n, u j * dotProduct (E.col j) z.ofLp := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl ?_
                intro j _
                ring
        _ = ρ⁻¹ * dotProduct u.ofLp (E.transpose.mulVec z.ofLp) := by
              simp [Matrix.mulVec, dotProduct, Matrix.col]
        _ = ρ⁻¹ * dotProduct (E.mulVec u.ofLp) z.ofLp := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ρ⁻¹ * dotProduct z.ofLp z.ofLp := by
              simp [z, Matrix.toLpLin_apply]
        _ = ρ⁻¹ * ‖z‖ ^ 2 := by rw [hdotself]
    have hu_sq :
        ∑ j : Fin n, (ρ⁻¹ * u j) ^ 2 = ρ⁻¹ ^ 2 * ‖u‖ ^ 2 := by
      -- The quadratic coefficient factors through the Euclidean norm square of `u`.
      calc
        ∑ j : Fin n, (ρ⁻¹ * u j) ^ 2 = ρ⁻¹ ^ 2 * ∑ j : Fin n, (u j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
        _ = ρ⁻¹ ^ 2 * ‖u‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
    have hcross2 :
        ∑ j : Fin n, 2 * (ρ⁻¹ * u j * dotProduct (E.col j) z.ofLp) =
          2 * (ρ⁻¹ * ‖z‖ ^ 2) := by
      simpa [Finset.mul_sum] using congrArg (fun t : ℝ => 2 * t) hcross
    have hquad :
        ∑ j : Fin n, (ρ⁻¹ * u j) ^ 2 * ‖z‖ ^ 2 =
          (ρ⁻¹ ^ 2 * ‖u‖ ^ 2) * ‖z‖ ^ 2 := by
      rw [← Finset.sum_mul, hu_sq]
    -- Summing the column expansions yields the exact Frobenius identity.
    calc
      ∑ j : Fin n,
          (l2Norm (E.col j) ^ 2 - 2 * (ρ⁻¹ * u j * dotProduct (E.col j) z.ofLp) +
            (ρ⁻¹ * u j) ^ 2 * ‖z‖ ^ 2)
          = (∑ j : Fin n, l2Norm (E.col j) ^ 2) - 2 * (ρ⁻¹ * ‖z‖ ^ 2) +
              (ρ⁻¹ ^ 2 * ‖u‖ ^ 2) * ‖z‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross2, hquad]
      _ = ‖E‖ ^ 2 - 2 * (ρ⁻¹ * ‖z‖ ^ 2) + (ρ⁻¹ ^ 2 * ‖u‖ ^ 2) * ‖z‖ ^ 2 := by
            rw [hnorm_E]
      _ = ‖E‖ ^ 2 + ((-2 * ρ + ‖u‖ ^ 2) / ρ ^ 2) * ‖z‖ ^ 2 := by
            field_simp [hρ]
            ring

/-- The Frobenius norm of the scaled outer product of `E u` and `u - v` is bounded by
`|ρ|⁻¹ * ‖E‖ * ‖u‖ * ‖u - v‖`. -/
private lemma frobenius_rank_one_residual_correction_le
    (E : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    ‖ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) (u - v)‖ ≤
      |ρ|⁻¹ * ‖E‖ * ‖u‖ * ‖u - v‖ := by
  -- Separate the scalar factor, identify the rank-one Frobenius norm, and then apply the
  -- matrix-vector estimate `‖E u‖ ≤ ‖E‖ ‖u‖`.
  calc
    ‖ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) (u - v)‖
      = ‖ρ⁻¹‖ * ‖Matrix.vecMulVec (E.toEuclideanLin u) (u - v)‖ := by
          rw [norm_smul]
    _ = |ρ|⁻¹ * (‖E.toEuclideanLin u‖ * ‖u - v‖) := by
          rw [Real.norm_eq_abs, abs_inv, frobenius_norm_vecMulVec_eq]
    _ ≤ |ρ|⁻¹ * ((‖E‖ * ‖u‖) * ‖u - v‖) := by
          have hmulvec : ‖E.toEuclideanLin u‖ ≤ ‖E‖ * ‖u‖ := by
            simpa [Matrix.toLpLin_apply (p := (2 : ENNReal)) (q := (2 : ENNReal)), l2Norm, lpNorm] using
              (matrixMulVecTwoNorm_le_matrixFrobeniusNorm_mul_vectorTwoNorm E u.ofLp)
          gcongr
    _ = |ρ|⁻¹ * ‖E‖ * ‖u‖ * ‖u - v‖ := by ring

/-- A positive `ρ` with `(1 - β) * ‖u‖ ^ 2 ≤ ρ` bounds the Frobenius
contraction coefficient `(2 * ρ - ‖u‖ ^ 2) / ρ ^ 2` from below. -/
private lemma projector_coefficient_le_of_lower_curvature
    (β ρ : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hρpos : 0 < ρ)
    (hlower : (1 - β) * ‖u‖ ^ 2 ≤ ρ) :
    ((1 - 2 * β) / (1 - β)) / ρ ≤ (2 * ρ - ‖u‖ ^ 2) / ρ ^ 2 := by
  rcases hβ with ⟨hβ0, hβ13⟩
  have hβlt1 : β < 1 := by
    nlinarith
  have h1mb_pos : 0 < 1 - β := by
    nlinarith
  have hmult : ‖u‖ ^ 2 * (1 - β) ≤ ρ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hlower
  have hnorm_le : ‖u‖ ^ 2 ≤ ρ / (1 - β) := by
    exact (le_div_iff₀ h1mb_pos).2 hmult
  have hρsq_pos : 0 < ρ ^ 2 := by
    positivity
  have hρne : ρ ≠ 0 := ne_of_gt hρpos
  have hrewrite :
      ((1 - 2 * β) / (1 - β)) / ρ =
        (((1 - 2 * β) / (1 - β)) * ρ) / ρ ^ 2 := by
    field_simp [pow_two, hρne]
  -- Put both sides over the common positive denominator `ρ²`.
  rw [hrewrite]
  refine (div_le_iff₀ hρsq_pos).2 ?_
  rw [show (2 * ρ - ‖u‖ ^ 2) / ρ ^ 2 * ρ ^ 2 = 2 * ρ - ‖u‖ ^ 2 by
    field_simp [pow_two, hρne]]
  have hgap :
      2 * ρ - ‖u‖ ^ 2 - (((1 - 2 * β) / (1 - β)) * ρ) = ρ / (1 - β) - ‖u‖ ^ 2 := by
    field_simp [h1mb_pos.ne']
    ring
  nlinarith [hnorm_le, hgap]

/-- For positive `ρ ≤ (1 + β) * ‖u‖ ^ 2` and nonzero `u`, the normalized
contraction coefficient divided by `‖u‖ ^ 2` is at most `((1 - 2 * β) / (1 - β)) / ρ`. -/
private lemma alpha_div_norm_sq_le_projector_bridge
    (β ρ : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hu : u ≠ 0)
    (hρpos : 0 < ρ)
    (hupper : ρ ≤ (1 + β) * ‖u‖ ^ 2) :
    ((1 - 2 * β) / (1 - β ^ 2)) / ‖u‖ ^ 2 ≤ ((1 - 2 * β) / (1 - β)) / ρ := by
  rcases hβ with ⟨hβ0, hβ13⟩
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu_sq_pos : 0 < ‖u‖ ^ 2 := by
    positivity
  have h1mb_pos : 0 < 1 - β := by
    nlinarith
  have h1pb_pos : 0 < 1 + β := by
    nlinarith
  have hcoef_nonneg : 0 ≤ (1 - 2 * β) / (1 - β) := by
    refine div_nonneg ?_ h1mb_pos.le
    nlinarith
  have hrecip : 1 / ((1 + β) * ‖u‖ ^ 2) ≤ 1 / ρ := by
    -- The upper curvature bound reverses under reciprocals because both sides are positive.
    exact one_div_le_one_div_of_le hρpos hupper
  have hscaled :
      ((1 - 2 * β) / (1 - β)) * (1 / ((1 + β) * ‖u‖ ^ 2)) ≤
        ((1 - 2 * β) / (1 - β)) * (1 / ρ) := by
    exact mul_le_mul_of_nonneg_left hrecip hcoef_nonneg
  have hbeta_sq : 1 - β ^ 2 = (1 - β) * (1 + β) := by
    ring
  have hleft :
      ((1 - 2 * β) / (1 - β ^ 2)) / ‖u‖ ^ 2 =
        ((1 - 2 * β) / (1 - β)) * (1 / ((1 + β) * ‖u‖ ^ 2)) := by
    rw [hbeta_sq]
    field_simp [pow_two, h1mb_pos.ne', h1pb_pos.ne', hu_sq_pos.ne']
  have hright :
      ((1 - 2 * β) / (1 - β)) / ρ =
        ((1 - 2 * β) / (1 - β)) * (1 / ρ) := by
    field_simp [hρpos.ne', h1mb_pos.ne']
  -- Rewriting both sides isolates the reciprocal comparison `1 / ((1 + β) ‖u‖²) ≤ 1 / ρ`.
  rw [hleft, hright]
  exact hscaled

/-- For `β < 1` and nonzero `u`, the lower bound `(1 - β) * ‖u‖ ^ 2 ≤ ρ`
implies `|ρ|⁻¹ * ‖u‖ ≤ (1 - β)⁻¹ / ‖u‖`. -/
private lemma residual_coefficient_le_of_lower_curvature
    (β ρ : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hβ : β < 1)
    (hu : u ≠ 0)
    (hlower : (1 - β) * ‖u‖ ^ 2 ≤ ρ) :
    |ρ|⁻¹ * ‖u‖ ≤ (1 - β)⁻¹ / ‖u‖ := by
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu_sq_pos : 0 < ‖u‖ ^ 2 := by
    positivity
  have h1mb_pos : 0 < 1 - β := by
    nlinarith
  have hlower_pos : 0 < (1 - β) * ‖u‖ ^ 2 := by
    exact mul_pos h1mb_pos hu_sq_pos
  have hρpos : 0 < ρ := lt_of_lt_of_le hlower_pos hlower
  have hrecip : 1 / ρ ≤ 1 / ((1 - β) * ‖u‖ ^ 2) := by
    -- The lower curvature bound reverses under reciprocals because both sides are positive.
    exact one_div_le_one_div_of_le hlower_pos hlower
  have hscaled :
      ‖u‖ * (1 / ρ) ≤ ‖u‖ * (1 / ((1 - β) * ‖u‖ ^ 2)) := by
    exact mul_le_mul_of_nonneg_left hrecip (norm_nonneg u)
  have hlhs : |ρ|⁻¹ * ‖u‖ = ‖u‖ * (1 / ρ) := by
    rw [abs_of_pos hρpos]
    ring
  have hrhs : ‖u‖ * (1 / ((1 - β) * ‖u‖ ^ 2)) = (1 - β)⁻¹ / ‖u‖ := by
    field_simp [pow_two, h1mb_pos.ne', hu_norm_pos.ne']
  -- Rewrite both sides into a single reciprocal comparison and apply the scaled inequality.
  calc
    |ρ|⁻¹ * ‖u‖ = ‖u‖ * (1 / ρ) := hlhs
    _ ≤ ‖u‖ * (1 / ((1 - β) * ‖u‖ ^ 2)) := hscaled
    _ = (1 - β)⁻¹ / ‖u‖ := hrhs

/-- For nonzero `u`, `β ∈ [0, 1 / 3]`, and `ρ` between `(1 - β) * ‖u‖ ^ 2`
and `(1 + β) * ‖u‖ ^ 2`, right multiplication by `I - ρ⁻¹ uuᵀ` bounds the Frobenius norm
by `√(1 - α * θ ^ 2) * ‖E‖`, where `α` is the rank-one contraction coefficient and
`θ` is the normalized Euclidean action of `E` on `u`. -/
theorem frobenius_norm_right_mul_rank_one_self_le
    (E : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n))
    (β ρ : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 3)) (hu : u ≠ 0)
    (hlower : (1 - β) * ‖u‖ ^ 2 ≤ ρ) (hupper : ρ ≤ (1 + β) * ‖u‖ ^ 2) :
    ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)‖ ≤
      Real.sqrt (1 - ((1 - 2 * β) / (1 - β ^ 2)) *
        (‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖)) ^ 2) * ‖E‖ := by
  by_cases hE : E = 0
  · -- The zero matrix is the trivial endpoint of the Frobenius estimate.
    simp [hE]
  · let α : ℝ := (1 - 2 * β) / (1 - β ^ 2)
    let θ : ℝ := ‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖)
    have hβlt1 : β < 1 := by
      nlinarith [hβ.2]
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hE_norm_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
    have hρpos : 0 < ρ :=
      (mul_pos (sub_pos.mpr hβlt1) (pow_pos hu_norm_pos 2)).trans_le hlower
    have hαIcc : α ∈ Set.Icc (3 / 8 : ℝ) 1 := by
      simpa [α] using rank_one_contraction_coefficient_mem_Icc β hβ
    have hθIcc : θ ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [θ] using norm_apply_div_frobenius_norm_mul_norm_mem_Icc E u
    have hcoeff :
        α / ‖u‖ ^ 2 ≤ (2 * ρ - ‖u‖ ^ 2) / ρ ^ 2 := by
      exact le_trans
        (by
          simpa [α] using
            alpha_div_norm_sq_le_projector_bridge β ρ u hβ hu hρpos hupper)
        (projector_coefficient_le_of_lower_curvature β ρ u hβ hρpos hlower)
    have hθsq_le_one : θ ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hθIcc.1 zero_le_one).2 hθIcc.2
    have hsqrt_arg_nonneg : 0 ≤ 1 - α * θ ^ 2 := by
      exact sub_nonneg.mpr <|
        (mul_le_mul_of_nonneg_right hαIcc.2 (sq_nonneg θ)).trans (by simpa using hθsq_le_one)
    have htheta_expand :
        (1 - α * θ ^ 2) * ‖E‖ ^ 2 =
          ‖E‖ ^ 2 + (-(α / ‖u‖ ^ 2)) * ‖E.toEuclideanLin u‖ ^ 2 := by
      -- Expand the normalized angle only once, using that `‖E‖` and `‖u‖` are nonzero.
      dsimp [θ]
      field_simp [pow_two, hE_norm_pos.ne', hu_norm_pos.ne']
      ring
    have hsq_core :
        ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)‖ ^ 2 ≤
          (1 - α * θ ^ 2) * ‖E‖ ^ 2 := by
      have hcoeff_neg :
          ((-2 * ρ + ‖u‖ ^ 2) / ρ ^ 2) ≤ -(α / ‖u‖ ^ 2) := by
        have hrewrite :
            ((-2 * ρ + ‖u‖ ^ 2) / ρ ^ 2) = -((2 * ρ - ‖u‖ ^ 2) / ρ ^ 2) := by
          ring
        rw [hrewrite]
        nlinarith [hcoeff]
      have hmul :
          ((-2 * ρ + ‖u‖ ^ 2) / ρ ^ 2) * ‖E.toEuclideanLin u‖ ^ 2 ≤
            (-(α / ‖u‖ ^ 2)) * ‖E.toEuclideanLin u‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right hcoeff_neg (sq_nonneg ‖E.toEuclideanLin u‖)
      -- Apply the scalar coefficient bound to the exact Frobenius identity.
      calc
        ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)‖ ^ 2
            = ‖E‖ ^ 2 + ((-2 * ρ + ‖u‖ ^ 2) / ρ ^ 2) * ‖E.toEuclideanLin u‖ ^ 2 := by
                rw [frobenius_norm_right_mul_rank_one_sq]
        _ ≤ ‖E‖ ^ 2 + (-(α / ‖u‖ ^ 2)) * ‖E.toEuclideanLin u‖ ^ 2 := by
              nlinarith [hmul]
        _ = (1 - α * θ ^ 2) * ‖E‖ ^ 2 := by
              exact htheta_expand.symm
    have hmain :
        ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)‖ ≤ Real.sqrt (1 - α * θ ^ 2) * ‖E‖ := by
      -- Compare squares first, then take square roots at the very end.
      refine
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg E))).1 ?_
      calc
        ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)‖ ^ 2 ≤ (1 - α * θ ^ 2) * ‖E‖ ^ 2 := hsq_core
        _ = (Real.sqrt (1 - α * θ ^ 2) * ‖E‖) ^ 2 := by
              calc
                (1 - α * θ ^ 2) * ‖E‖ ^ 2
                    = (Real.sqrt (1 - α * θ ^ 2)) ^ 2 * ‖E‖ ^ 2 := by
                        rw [Real.sq_sqrt hsqrt_arg_nonneg]
                _ = (Real.sqrt (1 - α * θ ^ 2) * ‖E‖) ^ 2 := by
                        ring
    simpa only [α, θ] using hmain

/-- Under the pairing bounds for the self outer product, replacing its right vector `u`
by `v` adds at most `((1 - β)⁻¹ * ‖v - u‖ / ‖u‖) * ‖E‖` to the Frobenius bound. -/
theorem frobenius_norm_right_mul_rank_one_mixed_le
    (E : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n))
    (β ρ : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 3)) (hu : u ≠ 0)
    (hlower : (1 - β) * ‖u‖ ^ 2 ≤ ρ) (hupper : ρ ≤ (1 + β) * ‖u‖ ^ 2) :
    ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u v)‖ ≤
      (Real.sqrt (1 - ((1 - 2 * β) / (1 - β ^ 2)) *
        (‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖)) ^ 2) +
        (1 - β)⁻¹ * ‖v - u‖ / ‖u‖) * ‖E‖ := by
  let α : ℝ := (1 - 2 * β) / (1 - β ^ 2)
  have hβlt1 : β < 1 := by
    nlinarith [hβ.2]
  have hproj :
      ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)‖ ≤
        Real.sqrt (1 - α * (‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖)) ^ 2) * ‖E‖ := by
    simpa only [α] using
      frobenius_norm_right_mul_rank_one_self_le E u β ρ hβ hu hlower hupper
  have hresidual_scalar :
      |ρ|⁻¹ * ‖u‖ ≤ (1 - β)⁻¹ / ‖u‖ := by
    exact residual_coefficient_le_of_lower_curvature β ρ u hβlt1 hu hlower
  have hcorr :
      ‖ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) (u - v)‖ ≤
        ((1 - β)⁻¹ * ‖u - v‖ / ‖u‖) * ‖E‖ := by
    calc
      ‖ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) (u - v)‖
          ≤ |ρ|⁻¹ * ‖E‖ * ‖u‖ * ‖u - v‖ := by
            exact frobenius_rank_one_residual_correction_le E u v ρ
      _ ≤ ((1 - β)⁻¹ / ‖u‖) * ‖E‖ * ‖u - v‖ := by
            have hscaled :
                (|ρ|⁻¹ * ‖u‖) * (‖E‖ * ‖u - v‖) ≤
                  ((1 - β)⁻¹ / ‖u‖) * (‖E‖ * ‖u - v‖) := by
              exact mul_le_mul_of_nonneg_right hresidual_scalar
                (mul_nonneg (norm_nonneg E) (norm_nonneg (u - v)))
            simpa [mul_assoc, mul_comm, mul_left_comm] using hscaled
      _ = ((1 - β)⁻¹ * ‖u - v‖ / ‖u‖) * ‖E‖ := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
  have hsplit :
      E * (1 - ρ⁻¹ • Matrix.vecMulVec u v) =
        E * (1 - ρ⁻¹ • Matrix.vecMulVec u u) +
          ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) (u - v) := by
    -- Split the mixed update into the self update and a rank-one residual.
    calc
      E * (1 - ρ⁻¹ • Matrix.vecMulVec u v)
          = E * ((1 - ρ⁻¹ • Matrix.vecMulVec u u) + ρ⁻¹ • Matrix.vecMulVec u (u - v)) := by
              congr 1
              ext i j
              simp [Matrix.vecMulVec_apply]
              ring
      _ = E * (1 - ρ⁻¹ • Matrix.vecMulVec u u) + E * (ρ⁻¹ • Matrix.vecMulVec u (u - v)) := by
            rw [Matrix.mul_add]
      _ = E * (1 - ρ⁻¹ • Matrix.vecMulVec u u) +
            ρ⁻¹ • (E * Matrix.vecMulVec u (u - v)) := by
            rw [Matrix.mul_smul]
      _ = E * (1 - ρ⁻¹ • Matrix.vecMulVec u u) +
            ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) (u - v) := by
            congr 1
            ext i j
            simp [Matrix.mul_vecMulVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  calc
    ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u v)‖
        = ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u) +
            ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) (u - v)‖ := by
              rw [hsplit]
    _ ≤ ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)‖ +
          ‖ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) (u - v)‖ := by
            exact norm_add_le _ _
    _ ≤ Real.sqrt (1 - α * (‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖)) ^ 2) * ‖E‖ +
          (((1 - β)⁻¹ * ‖u - v‖ / ‖u‖) * ‖E‖) := by
            exact add_le_add hproj hcorr
    _ = (Real.sqrt (1 - α * (‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖)) ^ 2) +
          (1 - β)⁻¹ * ‖u - v‖ / ‖u‖) * ‖E‖ := by
            ring
    _ = (Real.sqrt (1 - ((1 - 2 * β) / (1 - β ^ 2)) *
          (‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖)) ^ 2) +
        (1 - β)⁻¹ * ‖v - u‖ / ‖u‖) * ‖E‖ := by
          rw [norm_sub_rev u v]

/-- The Frobenius norm of the normalized outer product `(sᵀ s)⁻¹ u sᵀ`
is at most `‖u‖ / ‖s‖`, with total division at `s = 0`. -/
theorem frobenius_norm_normalized_vecMulVec_le
    (u : EuclideanSpace ℝ (Fin m)) (s : EuclideanSpace ℝ (Fin n)) :
    ‖((((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec u s : Matrix (Fin m) (Fin n) ℝ))‖ ≤ ‖u‖ / ‖s‖ := by
  by_cases hs : s = 0
  · -- The degenerate branch collapses because the rank-one factor itself is zero.
    subst hs
    simp
  · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
    have hdot : dotProduct s s = ‖s‖ ^ (2 : ℕ) := by
      simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq s).symm
    have hdot_nonneg : 0 ≤ dotProduct s s := by
      rw [hdot]
      positivity
    have hrank :
        ((((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec u s : Matrix (Fin m) (Fin n) ℝ)) =
          Matrix.vecMulVec (((dotProduct s s)⁻¹ : ℝ) • u) s := by
      ext i j
      simp [Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]
    -- Rewrite the Frobenius norm of the rank-one matrix into a scalar times the exact
    -- Frobenius norm formula for `Matrix.vecMulVec`.
    calc
      ‖((((dotProduct s s)⁻¹ : ℝ) • Matrix.vecMulVec u s : Matrix (Fin m) (Fin n) ℝ))‖
          = ‖Matrix.vecMulVec (((dotProduct s s)⁻¹ : ℝ) • u) s‖ := by
              rw [hrank]
      _ = ‖(((dotProduct s s)⁻¹ : ℝ) • u)‖ * ‖s‖ := by
            simpa using
              Matrix.frobenius_norm_vecMulVec_eq (((dotProduct s s)⁻¹ : ℝ) • u) s
      _ = |(dotProduct s s)⁻¹| * (‖u‖ * ‖s‖) := by
            rw [norm_smul, Real.norm_eq_abs]
            ring
      _ = (dotProduct s s)⁻¹ * (‖u‖ * ‖s‖) := by
            rw [abs_of_nonneg (inv_nonneg.mpr hdot_nonneg)]
      _ = (‖s‖ ^ (2 : ℕ))⁻¹ * (‖u‖ * ‖s‖) := by
            rw [hdot]
      _ = (‖u‖ * ‖s‖) / ‖s‖ ^ (2 : ℕ) := by
            rw [div_eq_mul_inv, mul_comm]
      _ ≤ ‖u‖ / ‖s‖ := by
            exact le_of_eq <| by
              field_simp [hs_pos.ne']

/-- Right multiplication by the normalized rank-one projector complement reduces the squared
Frobenius norm of `E` by the squared norm of its action on the normalized direction `s`. -/
theorem frobenius_norm_mul_rankOneProjectorComplement_sq
    (E : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    ‖E * ((1 : Matrix (Fin n) (Fin n) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)‖ ^ 2 =
      ‖E‖ ^ 2 - (‖Matrix.toEuclideanLin E s‖ / ‖s‖) ^ 2 := by
  have hdot : dotProduct s s = ‖s‖ ^ (2 : ℕ) := by
    simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq s).symm
  calc
    ‖E * ((1 : Matrix (Fin n) (Fin n) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)‖ ^ 2
        = ‖E‖ ^ 2 +
            ((-2 * dotProduct s s + ‖s‖ ^ 2) / (dotProduct s s) ^ 2) *
              ‖Matrix.toEuclideanLin E s‖ ^ 2 := by
              simpa using
                (Matrix.frobenius_norm_right_mul_rank_one_sq E s (dotProduct s s))
    _ = ‖E‖ ^ 2 - (‖Matrix.toEuclideanLin E s‖ / ‖s‖) ^ 2 := by
          by_cases hs : s = 0
          · subst hs
            simp
          · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
            rw [hdot]
            field_simp [hs_pos.ne']
            ring

end Matrix
