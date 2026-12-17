/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.Ellipsoid

/-! # Ellipsoids with scalar shape matrix -/

public section

/-- A positive scalar multiple of the identity gives the closed ball of the
corresponding radius in the inverse quadratic form convention. -/
theorem affineEllipsoid_radius_sq_smul_one {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (h : 0 < R) :
    affineEllipsoid (R ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) c = Metric.closedBall c R := by
  have hr := sq_pos_of_pos h
  have he : (R ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (R^2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  ext x
  rw [affineEllipsoid, Set.mem_setOf_eq, he, Metric.mem_closedBall, dist_eq_norm]
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (x - c) = x - c := by
    simp [Matrix.toEuclideanLin]
  rw [map_smul, LinearMap.smul_apply, hone, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [inv_mul_le_iff₀ hr, mul_one, sq_le_sq₀ (norm_nonneg _) h.le]
