/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import ReasLib.Analysis.Matrix.EuclideanAction

/-!
# Inverse bounds for real matrices

A Hermitian matrix lies between the positive and negative scalar multiples
of the identity given by its operator norm. For a matrix within operator
norm distance `θ < 1` of the identity, the inverse has norm at most
`(1 - θ)⁻¹` and differs from the identity by at most `θ / (1 - θ)`.
In the Hermitian case its order bounds are `(1 + θ)⁻¹ I` and
`(1 - θ)⁻¹ I`. A strictly positive lower bound `μ` on the quadratic form
per squared vector norm also gives invertibility and an inverse norm
bound of `μ⁻¹`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 7 (quadratic-form lower bound).
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {θ : ℝ}

/-- A Hermitian real matrix lies between the scalar matrices determined by its Euclidean
operator norm. -/
private lemma hermitian_order_bounds_of_opNorm (D : Matrix ι ι ℝ)
    (hD : D.IsHermitian) :
    -(‖D‖ • (1 : Matrix ι ι ℝ)) ≤ D ∧
      D ≤ ‖D‖ • (1 : Matrix ι ι ℝ) := by
  have h_scalar_selfAdjoint (a : ℝ) : IsSelfAdjoint a := by
    rw [isSelfAdjoint_iff, star_trivial]
  have h_quadratic_abs (v : EuclideanSpace ℝ ι) :
      |⟪(Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) D v, v⟫_ℝ| ≤
        ‖D‖ * ‖v‖ ^ 2 := by
    calc
      |⟪(Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) D v, v⟫_ℝ| ≤
          ‖(Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) D v‖ * ‖v‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖D‖ * ‖v‖) * ‖v‖ := by
        gcongr
        exact ((Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) D).le_opNorm v
      _ = ‖D‖ * ‖v‖ ^ 2 := by ring
  constructor
  · rw [Matrix.le_iff, ← Matrix.isPositive_toEuclideanLin_iff]
    constructor
    · rw [Matrix.isSymmetric_toEuclideanLin_iff]
      exact hD.sub ((Matrix.isHermitian_one.smul (h_scalar_selfAdjoint _)).neg)
    · intro v
      change 0 ≤ ⟪(Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _)
        (D - -(‖D‖ • 1)) v, v⟫_ℝ
      rw [map_sub, map_neg, map_smul, map_one]
      simp only [_root_.sub_apply, _root_.neg_apply,
        _root_.smul_apply, one_apply_eq_self, inner_sub_left, inner_neg_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith [neg_le_of_abs_le (h_quadratic_abs v)]
  · rw [Matrix.le_iff, ← Matrix.isPositive_toEuclideanLin_iff]
    constructor
    · rw [Matrix.isSymmetric_toEuclideanLin_iff]
      exact (Matrix.isHermitian_one.smul (h_scalar_selfAdjoint _)).sub hD
    · intro v
      change 0 ≤ ⟪(Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _)
        (‖D‖ • 1 - D) v, v⟫_ℝ
      rw [map_sub, map_smul, map_one]
      simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith [le_of_abs_le (h_quadratic_abs v)]

/-- A Hermitian matrix within `θ` of the identity has inverse in the reciprocal
Loewner-order interval. -/
theorem nonsing_inv_mem_Icc_of_norm_sub_one_le
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hθ_nonneg : 0 ≤ θ) (hθ_lt : θ < 1) (hA_close : ‖A - 1‖ ≤ θ) :
    A⁻¹ ∈ Set.Icc ((1 / (1 + θ) : ℝ) • 1) ((1 / (1 - θ) : ℝ) • 1) := by
  classical
  have h_one_sub_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have h_one_add_pos : 0 < 1 + θ := by linarith
  -- The self-adjoint norm estimate gives the two scalar order bounds for `A`.
  have h_difference_bounds := hermitian_order_bounds_of_opNorm (A - 1)
    (hA.sub Matrix.isHermitian_one)
  have h_difference_upper : A - 1 ≤ θ • (1 : Matrix ι ι ℝ) := by
    calc
      A - 1 ≤ ‖A - 1‖ • (1 : Matrix ι ι ℝ) := h_difference_bounds.2
      _ ≤ θ • (1 : Matrix ι ι ℝ) := by
        exact smul_le_smul_of_nonneg_right hA_close zero_le_one
  have h_difference_lower : -(θ • (1 : Matrix ι ι ℝ)) ≤ A - 1 := by
    calc
      -(θ • (1 : Matrix ι ι ℝ)) ≤
          -(‖A - 1‖ • (1 : Matrix ι ι ℝ)) := by
        exact neg_le_neg (smul_le_smul_of_nonneg_right hA_close zero_le_one)
      _ ≤ A - 1 := h_difference_bounds.1
  have h_A_lower : (1 - θ) • (1 : Matrix ι ι ℝ) ≤ A := by
    have := add_le_add_right h_difference_lower 1
    calc
      (1 - θ) • (1 : Matrix ι ι ℝ) =
          1 + -(θ • (1 : Matrix ι ι ℝ)) := by module
      _ ≤ 1 + (A - 1) := this
      _ = A := by noncomm_ring
  have h_A_upper : A ≤ (1 + θ) • (1 : Matrix ι ι ℝ) := by
    have := add_le_add_right h_difference_upper 1
    calc
      A = 1 + (A - 1) := by noncomm_ring
      _ ≤ 1 + θ • (1 : Matrix ι ι ℝ) := this
      _ = (1 + θ) • (1 : Matrix ι ι ℝ) := by module
  have h_lower_nonneg :
      0 ≤ (1 - θ) • (1 : Matrix ι ι ℝ) :=
    smul_nonneg h_one_sub_pos.le zero_le_one
  have h_A_nonneg : 0 ≤ A := h_lower_nonneg.trans h_A_lower
  have h_A_unit : IsUnit A := by
    have h_one_sub_norm : ‖1 - A‖ < 1 := by
      rw [← norm_neg (1 - A), neg_sub]
      exact hA_close.trans_lt hθ_lt
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h_one_sub_norm
  have h_A_mul_inverse : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp h_A_unit)
  have h_mul_scalar (r : ℝ) :
      A * (r • (1 : Matrix ι ι ℝ)) = r • A := by
    rw [mul_smul_comm, mul_one]
  -- Conjugating each inverse difference by `A` reduces it to a product of commuting
  -- nonnegative matrices.
  have h_inverse_lower :
      (1 / (1 + θ) : ℝ) • (1 : Matrix ι ι ℝ) ≤ A⁻¹ := by
    rw [Matrix.le_iff]
    refine (Matrix.IsUnit.posSemidef_star_left_conjugate_iff
      (U := A) (x := A⁻¹ - (1 / (1 + θ)) • 1) h_A_unit).mp ?_
    have h_upper_difference : 0 ≤ (1 + θ) • (1 : Matrix ι ι ℝ) - A :=
      sub_nonneg.mpr h_A_upper
    have h_commute : Commute A ((1 + θ) • (1 : Matrix ι ι ℝ) - A) := by
      exact ((Commute.one_right A).smul_right (1 + θ)).sub_right (Commute.refl A)
    have h_product :
        0 ≤ A * ((1 + θ) • (1 : Matrix ι ι ℝ) - A) :=
      Commute.mul_nonneg h_A_nonneg h_upper_difference h_commute
    have h_reciprocal_nonneg : 0 ≤ 1 / (1 + θ) := by
      positivity
    have h_scaled_product :
        0 ≤ (1 / (1 + θ)) •
          (A * ((1 + θ) • (1 : Matrix ι ι ℝ) - A)) :=
      smul_nonneg h_reciprocal_nonneg h_product
    have h_scaled_product_posSemidef :
        ((1 / (1 + θ)) •
          (A * ((1 + θ) • (1 : Matrix ι ι ℝ) - A))).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp h_scaled_product
    have h_conjugate :
        star A * (A⁻¹ - (1 / (1 + θ)) • 1) * A =
          (1 / (1 + θ)) •
            (A * ((1 + θ) • (1 : Matrix ι ι ℝ) - A)) := by
      have h_reciprocal : (1 / (1 + θ)) * (1 + θ) = 1 := by
        field_simp
      simp only [hA.star_eq, mul_sub, sub_mul, h_A_mul_inverse, one_mul, h_mul_scalar,
        smul_mul_assoc, smul_sub, smul_smul, h_reciprocal, one_smul]
    exact h_conjugate.symm ▸ h_scaled_product_posSemidef
  have h_inverse_upper :
      A⁻¹ ≤ (1 / (1 - θ) : ℝ) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff]
    refine (Matrix.IsUnit.posSemidef_star_left_conjugate_iff
      (U := A) (x := (1 / (1 - θ)) • 1 - A⁻¹) h_A_unit).mp ?_
    have h_lower_difference : 0 ≤ A - (1 - θ) • (1 : Matrix ι ι ℝ) :=
      sub_nonneg.mpr h_A_lower
    have h_commute : Commute A (A - (1 - θ) • (1 : Matrix ι ι ℝ)) := by
      exact (Commute.refl A).sub_right ((Commute.one_right A).smul_right (1 - θ))
    have h_product :
        0 ≤ A * (A - (1 - θ) • (1 : Matrix ι ι ℝ)) :=
      Commute.mul_nonneg h_A_nonneg h_lower_difference h_commute
    have h_reciprocal_nonneg : 0 ≤ 1 / (1 - θ) := by
      positivity
    have h_scaled_product :
        0 ≤ (1 / (1 - θ)) •
          (A * (A - (1 - θ) • (1 : Matrix ι ι ℝ))) :=
      smul_nonneg h_reciprocal_nonneg h_product
    have h_scaled_product_posSemidef :
        ((1 / (1 - θ)) •
          (A * (A - (1 - θ) • (1 : Matrix ι ι ℝ)))).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp h_scaled_product
    have h_conjugate :
        star A * ((1 / (1 - θ)) • 1 - A⁻¹) * A =
          (1 / (1 - θ)) •
            (A * (A - (1 - θ) • (1 : Matrix ι ι ℝ))) := by
      have h_reciprocal : (1 / (1 - θ)) * (1 - θ) = 1 := by
        field_simp
      simp only [hA.star_eq, mul_sub, sub_mul, h_A_mul_inverse, one_mul, h_mul_scalar,
        smul_mul_assoc, smul_sub, smul_smul, h_reciprocal, one_smul]
    exact h_conjugate.symm ▸ h_scaled_product_posSemidef
  exact ⟨h_inverse_lower, h_inverse_upper⟩

/-- The inverse of a matrix less than one from the identity satisfies the expected
pointwise norm estimate. -/
private lemma norm_toEuclideanCLM_nonsing_inv_apply_le
    (A : Matrix ι ι ℝ) (hθ_lt : θ < 1)
    (hA_close : ‖A - 1‖ ≤ θ) (v : EuclideanSpace ℝ ι) :
    ‖(Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A⁻¹ v‖ ≤
      (1 / (1 - θ)) * ‖v‖ := by
  have h_one_sub_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have h_A_unit : IsUnit A := by
    have h_one_sub_norm : ‖1 - A‖ < 1 := by
      rw [← norm_neg (1 - A), neg_sub]
      exact hA_close.trans_lt hθ_lt
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h_one_sub_norm
  have h_A_mul_inverse : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp h_A_unit)
  let u := (Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A⁻¹ v
  have h_A_u :
      (Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A u = v := by
    dsimp only [u]
    change (((Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A) *
      ((Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A⁻¹)) v = v
    rw [← map_mul, h_A_mul_inverse, map_one, one_apply_eq_self]
  have h_error_u :
      ‖u - (Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A u‖ ≤
        θ * ‖u‖ := by
    calc
      ‖u - (Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A u‖ =
          ‖(Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) (1 - A) u‖ := by
        rw [map_sub, map_one, _root_.sub_apply, one_apply_eq_self]
      _ ≤ ‖1 - A‖ * ‖u‖ :=
        ((Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) (1 - A)).le_opNorm u
      _ = ‖A - 1‖ * ‖u‖ := by rw [← norm_neg (A - 1), neg_sub]
      _ ≤ θ * ‖u‖ := mul_le_mul_of_nonneg_right hA_close (norm_nonneg u)
  have h_u_bound : (1 - θ) * ‖u‖ ≤ ‖v‖ := by
    have h_triangle : ‖u‖ ≤ ‖u - (Matrix.toEuclideanCLM :
        Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A u‖ +
        ‖(Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A u‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u -
        (Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A u)
        ((Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A u)
    calc
      (1 - θ) * ‖u‖ ≤
          ‖(Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A u‖ := by
        linarith
      _ = ‖v‖ := congrArg norm h_A_u
  change ‖u‖ ≤ (1 / (1 - θ)) * ‖v‖
  have h_reciprocal_nonneg : 0 ≤ 1 / (1 - θ) := by
    positivity
  calc
    ‖u‖ = (1 / (1 - θ)) * ((1 - θ) * ‖u‖) := by field_simp
    _ ≤ (1 / (1 - θ)) * ‖v‖ :=
      mul_le_mul_of_nonneg_left h_u_bound h_reciprocal_nonneg

/-- The inverse matrix map has operator norm at most `(1 - θ)⁻¹` when the matrix is within
`θ < 1` of the identity. -/
theorem norm_nonsing_inv_le_of_norm_sub_one_le
    (A : Matrix ι ι ℝ) (hθ_lt : θ < 1)
    (hA_close : ‖A - 1‖ ≤ θ) :
    ‖A⁻¹‖ ≤
      1 / (1 - θ) := by
  -- Transport the pointwise bound to the Euclidean operator norm.
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have h_reciprocal_nonneg : 0 ≤ 1 / (1 - θ) := by
    positivity
  exact ((Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ] _) A⁻¹).opNorm_le_bound
    h_reciprocal_nonneg (norm_toEuclideanCLM_nonsing_inv_apply_le (θ := θ) A hθ_lt hA_close)

/-- The inverse of a matrix within `θ < 1` of the identity differs from the identity by
norm at most `θ / (1 - θ)`. -/
theorem norm_nonsing_inv_sub_one_le
    (A : Matrix ι ι ℝ) (hθ_lt : θ < 1)
    (hA_close : ‖A - 1‖ ≤ θ) : ‖A⁻¹ - 1‖ ≤ θ / (1 - θ) := by
  have h_one_sub_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have h_A_unit : IsUnit A := by
    have h_one_sub_norm : ‖1 - A‖ < 1 := by
      rw [← norm_neg (1 - A), neg_sub]
      exact hA_close.trans_lt hθ_lt
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h_one_sub_norm
  have h_inverse_norm : ‖A⁻¹‖ ≤ 1 / (1 - θ) :=
    norm_nonsing_inv_le_of_norm_sub_one_le (θ := θ) A hθ_lt hA_close
  have h_reciprocal_nonneg : 0 ≤ 1 / (1 - θ) := by
    positivity
  -- Factor the inverse error and apply submultiplicativity.
  have h_inverse_mul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp h_A_unit)
  have h_error_factor : A⁻¹ - 1 = A⁻¹ * (1 - A) := by
    calc
      A⁻¹ - 1 = A⁻¹ - A⁻¹ * A := by rw [h_inverse_mul]
      _ = A⁻¹ * (1 - A) := by noncomm_ring
  rw [h_error_factor]
  calc
    ‖A⁻¹ * (1 - A)‖ ≤ ‖A⁻¹‖ * ‖1 - A‖ := Matrix.l2_opNorm_mul _ _
    _ = ‖A⁻¹‖ * ‖A - 1‖ := by rw [← norm_neg (A - 1), neg_sub]
    _ ≤ (1 / (1 - θ)) * θ :=
      mul_le_mul h_inverse_norm hA_close (norm_nonneg _) h_reciprocal_nonneg
    _ = θ / (1 - θ) := by ring

/-- If the Euclidean quadratic form of a real square matrix `A` is bounded below by
`μ * ‖u‖²` for every vector `u` and `μ > 0`, then `A` is a unit and its inverse has
Euclidean operator norm at most `1 / μ`. -/
theorem isUnit_and_inv_opNorm_le_of_quadratic_lower
    (A : Matrix (ι) (ι) ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hLower :
      ∀ u : EuclideanSpace ℝ ι, μ * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ (Matrix.toEuclideanLin A u) u) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ 1 / μ := by
  have hKernelZero :
      ∀ z : ι → ℝ, A.mulVec z = 0 → z = 0 := by
    intro z hz
    by_contra hz_ne
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 z
    have hu_ne : u ≠ 0 := by
      simpa [u] using hz_ne
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hLeftPos : 0 < μ * ‖u‖ ^ (2 : ℕ) := by
      positivity
    have hAu_zero : Matrix.toEuclideanLin A u = 0 := by
      apply WithLp.ofLp_injective
      simpa [u, Matrix.ofLp_toEuclideanCLM]
        using hz
    have hInnerZero : inner ℝ (Matrix.toEuclideanLin A u) u = 0 := by
      simp [hAu_zero]
    have hLoweru := hLower u
    linarith
  have hInjective : Function.Injective A.mulVec := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hKernelZero
    simpa [Matrix.mulVec_sub, hxy]
  have hAUnit : IsUnit A := (Matrix.mulVec_injective_iff_isUnit).mp hInjective
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAUnit
  have hInvApply :
      ∀ v : EuclideanSpace ℝ ι, ‖Matrix.toEuclideanLin (A⁻¹) v‖ ≤ (1 / μ) * ‖v‖ := by
    intro v
    let u : EuclideanSpace ℝ ι := Matrix.toEuclideanLin (A⁻¹) v
    by_cases hu : u = 0
    · simp [u, hu, hμ.le]
      positivity
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hAu : Matrix.toEuclideanLin A u = v := by
      dsimp [u]
      rw [Matrix.toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hdet,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    have hBound :
        μ * ‖u‖ ^ (2 : ℕ) ≤ ‖v‖ * ‖u‖ := by
      calc
        μ * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ (Matrix.toEuclideanLin A u) u := hLower u
        _ = inner ℝ v u := by rw [hAu]
        _ ≤ ‖v‖ * ‖u‖ := real_inner_le_norm _ _
    have hLinear : μ * ‖u‖ ≤ ‖v‖ := by
      nlinarith
    have hDiv : ‖u‖ ≤ ‖v‖ / μ := by
      exact (le_div_iff₀ hμ).2 (by nlinarith)
    simpa [u, div_eq_mul_inv, mul_comm] using hDiv
  refine ⟨hAUnit, ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM (A⁻¹)]
  exact
    ContinuousLinearMap.opNorm_le_bound
      ((Matrix.toEuclideanCLM :
        Matrix (ι) (ι) ℝ ≃⋆ₐ[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (A⁻¹))
      (by positivity) hInvApply

end Matrix
