/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Ellipsoid
public import ReasLib.Analysis.Matrix.EuclideanSeminorm

/-!
# Matrix ellipsoids of arbitrary radius

`matrixEllipsoid` bounds the square root of the inverse-matrix quadratic
form of the displacement from its center. For a positive-definite shape
matrix this is a bound in the associated dual norm. Radius one recovers
the affine ellipsoid, and using the inverse shape matrix at center zero
gives the primal unit ball. Positive definiteness also gives compactness
of the affine ellipsoid and convexity in the centered case.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

public section

noncomputable section

open Matrix
open scoped EllipsoidNotation PositiveDefMatrixNorm

variable {n : ℕ}

/-- The matrix ellipsoid with center `v`, shape matrix `G`, and radius `r` consists of the
points `s` for which `√⟪G⁻¹ (s - v), s - v⟫ ≤ r`. The formula is defined for any `G`.
When `G` is positive definite, the square root is the `G`-dual distance from `v` to `s`. -/
@[expose] def matrixEllipsoid (G : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {s | Real.sqrt (inner ℝ ((toEuclideanLin G⁻¹) (s - v)) (s - v)) ≤ r}

/-- The centered matrix ellipsoid of radius `r` is the matrix ellipsoid with center zero. -/
abbrev centeredMatrixEllipsoid (G : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  matrixEllipsoid G 0 r

namespace EllipsoidNotation

scoped notation:max "W[" r:arg "](" v:arg ", " G:arg ")" => matrixEllipsoid G v r

scoped notation:max "W[" r:arg "](" G:arg ")" => centeredMatrixEllipsoid G r

end EllipsoidNotation

open scoped EllipsoidNotation

/-- A point belongs to `W[r](v, G)` exactly when the square root of its displacement's inverse
quadratic form is at most `r`. -/
theorem mem_matrixEllipsoid_iff
    {G : Matrix (Fin n) (Fin n) ℝ} {v s : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    s ∈ W[r](v, G) ↔
      Real.sqrt (inner ℝ ((toEuclideanLin G⁻¹) (s - v)) (s - v)) ≤ r :=
  Iff.rfl

/-- A point belongs to the centered ellipsoid `W[r](G)` exactly when the square root of its
inverse quadratic form is at most `r`. -/
theorem mem_centeredMatrixEllipsoid_iff
    {G : Matrix (Fin n) (Fin n) ℝ} {s : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    s ∈ W[r](G) ↔
      Real.sqrt (inner ℝ ((toEuclideanLin G⁻¹) s) s) ≤ r := by
  simpa only [sub_zero] using
    (mem_matrixEllipsoid_iff (G := G) (v := 0) (s := s) (r := r))

/-- The matrix ellipsoid of radius one is the affine ellipsoid with the same matrix and center. -/
theorem matrixEllipsoid_one_eq_affineEllipsoid
    (G : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    W[1](v, G) = E(G, v) := by
  ext s
  rw [mem_matrixEllipsoid_iff, mem_affineEllipsoid_iff, Real.sqrt_le_iff]
  simp

/-- The centered matrix ellipsoid of radius one is the affine ellipsoid centered at zero. -/
theorem centeredMatrixEllipsoid_one_eq_affineEllipsoid
    (G : Matrix (Fin n) (Fin n) ℝ) :
    W[1](G) = E(G, 0) :=
  matrixEllipsoid_one_eq_affineEllipsoid G 0

/-- For a positive-definite matrix `G`, membership in `W[r](v, G)` is equivalent to the
`G`-dual norm of `s - v` being at most `r`. -/
theorem mem_matrixEllipsoid_iff_dualNorm_le
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {v s : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    s ∈ W[r](v, G) ↔ ‖s - v‖[⟨G, hG⟩,*] ≤ r := by
  rw [mem_matrixEllipsoid_iff,
    positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv ⟨G, hG⟩ (s - v),
    real_inner_comm (s - v) (toEuclideanLin G⁻¹ (s - v))]

/-- For a positive-definite matrix `G`, membership in the centered ellipsoid `W[r](G)` is
equivalent to the `G`-dual norm of `s` being at most `r`. -/
theorem mem_centeredMatrixEllipsoid_iff_dualNorm_le
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {s : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    s ∈ W[r](G) ↔ ‖s‖[⟨G, hG⟩,*] ≤ r := by
  simpa only [sub_zero] using
    (mem_matrixEllipsoid_iff_dualNorm_le hG (v := 0) (s := s) (r := r))

/-- For a positive-definite matrix `G`, the affine ellipsoid of shape `G⁻¹` centered at
zero is the primal `G`-unit ball. -/
theorem mem_affineEllipsoid_inv_iff_norm_le_one
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ E(G.1⁻¹, (0 : EuclideanSpace ℝ (Fin n))) ↔ ‖x‖[G] ≤ 1 := by
  let GInv : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef} := ⟨G.1⁻¹, G.2.inv⟩
  rw [← centeredMatrixEllipsoid_one_eq_affineEllipsoid G.1⁻¹]
  rw [mem_centeredMatrixEllipsoid_iff_dualNorm_le G.2.inv]
  rw [positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv GInv x]
  rw [positiveDefMatrixNorm_def G x]
  have hdet : IsUnit G.1.det := (Matrix.isUnit_iff_isUnit_det G.1).mp G.2.isUnit
  simp [GInv, Matrix.nonsing_inv_nonsing_inv G.1 hdet, real_inner_comm]


/-- For a positive-definite matrix `G`, the centered radius-one ellipsoid of shape `G⁻¹`
is the closed unit ball of the primal `G`-norm. -/
theorem centeredMatrixEllipsoid_inv_one_eq_primalUnitBall
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) :
    W[1](G.1⁻¹) = {x : EuclideanSpace ℝ (Fin n) | ‖x‖[G] ≤ 1} := by
  rw [centeredMatrixEllipsoid_one_eq_affineEllipsoid G.1⁻¹]
  exact Set.ext (mem_affineEllipsoid_inv_iff_norm_le_one G)

/-- A positive-definite affine ellipsoid is compact at any center. -/
lemma affineEllipsoid_isCompact_of_posDef
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    IsCompact (E(G, v)) := by
  have hclosed : IsClosed (E(G, v) : Set (EuclideanSpace ℝ (Fin n))) := by
    -- The defining quadratic form is continuous, so the sublevel set at `1` is closed.
    refine isClosed_le ?_ continuous_const
    have hlin :
        Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (G⁻¹).toEuclideanLin (x - v) :=
      (LinearMap.continuous_of_finiteDimensional ((G⁻¹).toEuclideanLin)).comp
        (continuous_id.sub continuous_const)
    simpa [affineEllipsoid] using hlin.inner (continuous_id.sub continuous_const)
  exact Metric.isCompact_of_isClosed_isBounded hclosed (affineEllipsoid_bounded G v hG)

/-- `E(G, 0)` is convex because it is the closed unit ball of the dual
weighted seminorm. -/
lemma affineEllipsoid_convex_of_posDef
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    Convex ℝ (E(G, (0 : EuclideanSpace ℝ (Fin n)))) := by
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) := positiveDefMatrixNorm G⁻¹ hG.inv
  rw [← centeredMatrixEllipsoid_one_eq_affineEllipsoid G]
  -- Rewrite the ellipsoid as a closed seminorm ball and use the owner convexity theorem.
  have hball : W[1](G) = p.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x
    rw [mem_centeredMatrixEllipsoid_iff, Seminorm.mem_closedBall_zero]
    change _ ↔ positiveDefMatrixNorm G⁻¹ hG.inv x ≤ 1
    rw [show positiveDefMatrixNorm G⁻¹ hG.inv x = _ from
      positiveDefMatrixNorm_def ⟨G⁻¹, hG.inv⟩ x]
  rw [hball]
  exact p.convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

end
