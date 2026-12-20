/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Ellipsoid.Radius
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-!
# Volume of matrix ellipsoids

A matrix ellipsoid with positive-definite shape matrix has Lebesgue volume
equal to that of a Euclidean ball of the same radius times the square root
of the shape determinant. The formula is independent of the center and
is also given for real-valued volume.

In positive dimension, containment of a unit matrix ellipsoid in an
ellipsoid of radius `R` bounds the difference of their log determinants
by `2 n log R`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

public section

open Matrix MeasureTheory
open scoped EllipsoidNotation RealInnerProductSpace MatrixOrder

variable {n : ℕ}

/-- The Lebesgue volume of a matrix ellipsoid with positive-definite shape matrix `G`
and nonnegative radius `r` is `√det(G)` times the volume of the closed ball of radius `r`,
independently of the center `v`. -/
theorem matrixEllipsoid_volume
    (G : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) (hG : G.PosDef)
    {r : ℝ} (_hr : 0 ≤ r) :
    volume (W[r](v, G)) =
      ENNReal.ofReal (Real.sqrt G.det) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
  obtain ⟨B, hBunit, hBself, hfactor⟩ :=
    (CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self).mp
      hG.isStrictlyPositive
  have htranslate :
      W[r](v, G) = (fun y : EuclideanSpace ℝ (Fin n) ↦ y + (-v)) ⁻¹' W[r](G) := by
    ext y
    rw [Set.mem_preimage, mem_matrixEllipsoid_iff, mem_centeredMatrixEllipsoid_iff,
      sub_eq_add_neg]
  -- The inverse shape matrix is the Gram matrix of the inverse factor.
  have hInvFactor : G⁻¹ = B⁻¹ᴴ * B⁻¹ := by
    calc
      G⁻¹ = (B * B)⁻¹ := by rw [hfactor]
      _ = B⁻¹ * B⁻¹ := by rw [Matrix.mul_inv_rev]
      _ = B⁻¹ᴴ * B⁻¹ := by
        congr 1
        rw [Matrix.conjTranspose_nonsing_inv]
        change B⁻¹ = (star B)⁻¹
        exact congrArg Inv.inv hBself.symm
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (B⁻¹).toEuclideanLin
  -- The centered ellipsoid is the inverse image of the closed ball under `f`.
  have hcentered :
      W[r](G) = f ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    ext y
    rw [mem_centeredMatrixEllipsoid_iff, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right, hInvFactor, ← star_eq_conjTranspose]
    change Real.sqrt (inner ℝ (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (star (B⁻¹) * B⁻¹) y) y) ≤ r ↔
      ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B⁻¹) y‖ ≤ r
    rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
    exact Iff.of_eq (congrArg (fun t : ℝ ↦ t ≤ r)
      ((toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B⁻¹)).apply_norm_eq_sqrt_inner_adjoint_left y).symm)
  -- Convert the determinant of the linear map to the determinant of its matrix.
  have hdetLinInv : LinearMap.det f = (B.det)⁻¹ := by
    change LinearMap.det ((B⁻¹).toEuclideanLin) = (B.det)⁻¹
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
  have hdetLinInv_ne : LinearMap.det f ≠ 0 := by
    rw [hdetLinInv]
    exact inv_ne_zero ((Matrix.isUnit_iff_isUnit_det B).mp hBunit).ne_zero
  have hdetBabs : |B.det| = Real.sqrt G.det := by
    rw [hfactor, Matrix.det_mul]
    simpa [pow_two] using (Real.sqrt_sq_eq_abs B.det).symm
  rw [htranslate, MeasureTheory.measure_preimage_add_right volume (-v) (W[r](G)), hcentered,
    MeasureTheory.Measure.addHaar_preimage_linearMap volume hdetLinInv_ne, hdetLinInv, inv_inv,
    hdetBabs]

/-- The real-valued Lebesgue volume of an ellipsoid with center `v`, positive-definite
shape matrix `G` and nonnegative radius `r` is `√det(G)` times the real-valued volume of the
closed ball of radius `r`. -/
theorem matrixEllipsoid_volume_toReal
    (G : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) (hG : G.PosDef)
    {r : ℝ} (hr : 0 ≤ r) :
    (volume (W[r](v, G))).toReal =
      Real.sqrt G.det * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal := by
  rw [matrixEllipsoid_volume G v hG hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- The real-valued Lebesgue volume of a centered ellipsoid of nonnegative radius `r`
with positive-definite shape matrix `G` is `√det(G)` times the real-valued volume of
the closed ball of radius `r`. -/
theorem centeredMatrixEllipsoid_volume_toReal
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) {r : ℝ} (hr : 0 ≤ r) :
    (volume (W[r](G))).toReal =
      Real.sqrt G.det * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal := by
  exact matrixEllipsoid_volume_toReal G 0 hG hr

/-- In dimension `n ≥ 1`, if a unit ellipsoid lies inside an ellipsoid of radius `R`,
the difference of the log determinants of their positive-definite shape matrices
is at most `2 n log R`. The centers may differ. -/
theorem log_det_sub_le_of_unit_matrixEllipsoid_subset
    {G₁ G₀ : Matrix (Fin n) (Fin n) ℝ} {v₁ v₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hG₁ : G₁.PosDef) (hG₀ : G₀.PosDef) (hn : 1 ≤ n)
    (hsubset : W[1](v₁, G₁) ⊆ W[R](v₀, G₀)) :
    Real.log G₁.det - Real.log G₀.det ≤ 2 * (n : ℝ) * Real.log R := by
  have hcenter : v₁ ∈ W[1](v₁, G₁) := by simp [mem_matrixEllipsoid_iff]
  have hR_nonneg : 0 ≤ R :=
    (Real.sqrt_nonneg _).trans (mem_matrixEllipsoid_iff.mp (hsubset hcenter))
  have houter_finite : volume (W[R](v₀, G₀)) < ⊤ := by
    rw [matrixEllipsoid_volume G₀ v₀ hG₀ hR_nonneg]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  have hvolume := ENNReal.toReal_mono houter_finite.ne (measure_mono hsubset)
  have hscale :
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal =
        R ^ n * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
    rw [Measure.addHaar_closedBall' volume _ hR_nonneg, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR_nonneg _)]
  rw [matrixEllipsoid_volume G₁ v₁ hG₁ zero_le_one, matrixEllipsoid_volume G₀ v₀ hG₀ hR_nonneg,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    hscale] at hvolume
  have hball_pos : 0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hsqrt_le : Real.sqrt G₁.det ≤ R ^ n * Real.sqrt G₀.det := by
    apply le_of_mul_le_mul_right _ hball_pos
    simpa only [mul_assoc, mul_left_comm (R ^ n)] using hvolume
  have hsqrt₁_pos := Real.sqrt_pos.mpr hG₁.det_pos
  have hsqrt₀_pos := Real.sqrt_pos.mpr hG₀.det_pos
  have hR_pos : 0 < R := by
    have hpow_pos : 0 < R ^ n * Real.sqrt G₀.det := hsqrt₁_pos.trans_le hsqrt_le
    have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
    by_contra! hR
    rw [le_antisymm hR hR_nonneg, zero_pow hn_ne, zero_mul] at hpow_pos
    exact (lt_irrefl 0) hpow_pos
  have hlog := Real.log_le_log hsqrt₁_pos hsqrt_le
  rw [Real.log_mul (pow_ne_zero _ hR_pos.ne') hsqrt₀_pos.ne', Real.log_pow,
    Real.log_sqrt hG₁.det_pos.le, Real.log_sqrt hG₀.det_pos.le] at hlog
  linarith
