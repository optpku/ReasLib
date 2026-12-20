/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# Affine ellipsoids

An affine ellipsoid is the unit sublevel set of the inverse quadratic form about its center.
With a positive-definite shape matrix, it is bounded, its center is interior, and its volume
is the volume of the Euclidean unit ball times the square root of the matrix determinant.
The module also defines maximal-volume inscribed ellipsoids and their centers.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

variable {n : ℕ}

/-- The unit ellipsoid with shape matrix `H` and center `xBar` consists of the points whose
displacement from `xBar` has inverse quadratic form at most one. -/
@[expose] def affineEllipsoid (H : Matrix (Fin n) (Fin n) ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ ((H⁻¹).toEuclideanLin (x - xBar)) (x - xBar) ≤ 1}

namespace EllipsoidNotation

scoped notation:max "E(" H ", " xBar ")" => affineEllipsoid H xBar

end EllipsoidNotation

open scoped EllipsoidNotation

/-- Membership in `E(H, x̄)` is exactly the defining quadratic inequality. -/
theorem mem_affineEllipsoid_iff {H : Matrix (Fin n) (Fin n) ℝ} {xBar x : EuclideanSpace ℝ (Fin n)} :
    x ∈ E(H, xBar) ↔
      inner ℝ ((H⁻¹).toEuclideanLin (x - xBar)) (x - xBar) ≤ 1 :=
  Iff.rfl

/-- The center `x̄` always belongs to its ellipsoid `E(H, x̄)`. -/
theorem center_mem_affineEllipsoid (H : Matrix (Fin n) (Fin n) ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    xBar ∈ E(H, xBar) := by
  simp [affineEllipsoid]

/-- The center of a positive-definite ellipsoid lies in the interior of that ellipsoid. -/
theorem center_mem_interior_affineEllipsoid
    (H : Matrix (Fin n) (Fin n) ℝ) (xBar : EuclideanSpace ℝ (Fin n)) (hH : H.PosDef) :
    xBar ∈ interior (E(H, xBar) : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨m, hm, M, hM, hbound⟩ := posDef_exists_quadraticForm_bounds H⁻¹ hH.inv
  rw [mem_interior_iff_mem_nhds]
  have hball : Metric.ball xBar ((Real.sqrt M)⁻¹) ∈ nhds xBar :=
    Metric.ball_mem_nhds xBar (inv_pos.mpr (Real.sqrt_pos.2 hM))
  refine Filter.mem_of_superset hball ?_
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [mem_affineEllipsoid_iff]
  have hquad_le : inner ℝ (toEuclideanLin H⁻¹ (x - xBar)) (x - xBar) ≤ M * ‖x - xBar‖ ^ 2 :=
    (hbound (x - xBar)).2
  have hnorm_lt_sq : ‖x - xBar‖ ^ 2 < ((Real.sqrt M)⁻¹) ^ (2 : ℕ) := by
    nlinarith [norm_nonneg (x - xBar), inv_nonneg.mpr (Real.sqrt_nonneg M), hx]
  have hnorm_lt : ‖x - xBar‖ ^ 2 < M⁻¹ := by
    simpa [inv_pow, Real.sq_sqrt hM.le] using hnorm_lt_sq
  have hmul : M * ‖x - xBar‖ ^ 2 < M * M⁻¹ :=
    mul_lt_mul_of_pos_left hnorm_lt hM
  have hquad_lt : inner ℝ (toEuclideanLin H⁻¹ (x - xBar)) (x - xBar) < 1 := by
    exact lt_of_le_of_lt hquad_le (by simpa [hM.ne'] using hmul)
  exact le_of_lt hquad_lt

/-- A positive-definite ellipsoid `E(H, x̄)` is bounded. -/
theorem affineEllipsoid_bounded
    (H : Matrix (Fin n) (Fin n) ℝ) (xBar : EuclideanSpace ℝ (Fin n)) (hH : H.PosDef) :
    Bornology.IsBounded (E(H, xBar)) := by
  obtain ⟨m, hm, _, _, hbound⟩ := posDef_exists_quadraticForm_bounds H⁻¹ hH.inv
  refine (Metric.isBounded_iff_subset_closedBall xBar).2 ?_
  refine ⟨(Real.sqrt m)⁻¹, ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hquad :
      inner ℝ ((H⁻¹).toEuclideanLin (x - xBar)) (x - xBar) ≤ 1 :=
    (mem_affineEllipsoid_iff.1 hx)
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hnormsq_le : ‖x - xBar‖ ^ (2 : ℕ) ≤ m⁻¹ := by
    have hlower := (hbound (x - xBar)).1
    have hmul : m⁻¹ * (m * ‖x - xBar‖ ^ (2 : ℕ)) ≤ m⁻¹ * 1 := by
      exact mul_le_mul_of_nonneg_left (le_trans hlower hquad) (inv_nonneg.mpr hm.le)
    simpa [mul_assoc, hm0] using hmul
  have hsq : ‖x - xBar‖ ^ (2 : ℕ) ≤ ((Real.sqrt m)⁻¹) ^ (2 : ℕ) := by
    simpa [inv_pow, Real.sq_sqrt hm.le] using hnormsq_le
  nlinarith
    [norm_nonneg (x - xBar),
      inv_nonneg.mpr (Real.sqrt_nonneg m), hsq]

/-- If `A = Bᴴ * B`, the square root of the quadratic form of `A` at `x` is the Euclidean
norm of `Bx`. -/
private theorem sqrt_inner_eq_euclidean_image_norm
    (A B : Matrix (Fin n) (Fin n) ℝ) (hAeq : A = Bᴴ * B) (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (inner ℝ (A.toEuclideanLin x) x) = ‖B.toEuclideanLin x‖ := by
  rw [hAeq, ← star_eq_conjTranspose]
  change Real.sqrt (inner ℝ (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (star B * B) x) x) =
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B x‖
  rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
  exact ((toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B).apply_norm_eq_sqrt_inner_adjoint_left x).symm

/-- The real-valued Lebesgue volume of a positive-definite affine ellipsoid is `√det(H)` times
the volume of the unit closed ball. -/
theorem affineEllipsoid_volume_eq_sqrt_det_mul_closedBall
    (H : Matrix (Fin n) (Fin n) ℝ) (xBar : EuclideanSpace ℝ (Fin n)) (hH : H.PosDef) :
    (volume (E(H, xBar))).toReal =
      Real.sqrt H.det * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  obtain ⟨B, hBunit, hBself, hfactor⟩ :=
    (CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self).mp
      hH.isStrictlyPositive
  have htranslate : E(H, xBar) = (fun y : EuclideanSpace ℝ (Fin n) ↦ y + (-xBar)) ⁻¹' E(H, (0 : EuclideanSpace ℝ (Fin n))) := by
    -- Translation reduces the general ellipsoid to the centered one.
    ext y
    simp [affineEllipsoid, sub_eq_add_neg]
  have hInvFactor : H⁻¹ = B⁻¹ᴴ * B⁻¹ := by
    -- Inverting `H = B * B` gives the quadratic form needed for the preimage description.
    calc
      H⁻¹ = (B * B)⁻¹ := by
        rw [hfactor]
      _ = B⁻¹ * B⁻¹ := by
        rw [Matrix.mul_inv_rev]
      _ = B⁻¹ᴴ * B⁻¹ := by
        congr 1
        rw [Matrix.conjTranspose_nonsing_inv]
        change B⁻¹ = (star B)⁻¹
        exact congrArg Inv.inv hBself.symm
  have hzero : E(H, (0 : EuclideanSpace ℝ (Fin n))) = ((B⁻¹).toEuclideanLin) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    -- The centered ellipsoid is exactly the inverse image of the unit ball under `B⁻¹`.
    ext y
    simp [affineEllipsoid, Set.preimage, Metric.mem_closedBall, dist_eq_norm]
    have hsqrt := sqrt_inner_eq_euclidean_image_norm H⁻¹ B⁻¹ hInvFactor y
    constructor
    · intro hy
      have hsqrt_le : Real.sqrt (inner ℝ ((H⁻¹).toEuclideanLin y) y) ≤ 1 := by
        have h' : 0 ≤ (1 : ℝ) ∧ inner ℝ ((H⁻¹).toEuclideanLin y) y ≤ 1 ^ (2 : ℕ) := by
          simpa using hy
        exact (Real.sqrt_le_iff).2 h'
      simpa [hsqrt] using hsqrt_le
    · intro hy
      have hsqrt_le : Real.sqrt (inner ℝ ((H⁻¹).toEuclideanLin y) y) ≤ 1 := by
        simpa [hsqrt] using hy
      simpa using (Real.sqrt_le_iff.1 hsqrt_le).2
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (B⁻¹).toEuclideanLin
  have hdetLinInv : LinearMap.det f = (B.det)⁻¹ := by
    -- Identify the determinant of the Euclidean linear map with the determinant of its matrix.
    calc
      LinearMap.det f = (B⁻¹).det := by
        change LinearMap.det ((B⁻¹).toEuclideanLin) = (B⁻¹).det
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
      _ = (B.det)⁻¹ := by
        simp [Matrix.det_nonsing_inv]
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBunit
  have hdetLinInv_ne : LinearMap.det f ≠ 0 := by
    rw [hdetLinInv]
    exact inv_ne_zero hBdet.ne_zero
  have hdetBabs : |B.det| = Real.sqrt H.det := by
    rw [hfactor, Matrix.det_mul]
    simpa [pow_two, mul_comm] using (Real.sqrt_sq_eq_abs B.det).symm
  calc
    (volume (E(H, xBar))).toReal =
        (volume ((fun y : EuclideanSpace ℝ (Fin n) ↦ y + (-xBar)) ⁻¹' E(H, (0 : EuclideanSpace ℝ (Fin n))))).toReal := by
          rw [htranslate]
    _ = (volume (E(H, (0 : EuclideanSpace ℝ (Fin n))))).toReal := by
      rw [MeasureTheory.measure_preimage_add_right volume (-xBar) (E(H, (0 : EuclideanSpace ℝ (Fin n))))]
    _ = (volume (((B⁻¹).toEuclideanLin) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
      rw [hzero]
    _ =
        (ENNReal.ofReal |(LinearMap.det f)⁻¹| *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
            rw [MeasureTheory.Measure.addHaar_preimage_linearMap volume hdetLinInv_ne]
    _ = |(LinearMap.det f)⁻¹| *
          (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    _ = |B.det| * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
      have hdet_abs : |(LinearMap.det f)⁻¹| = |B.det| := by
        rw [hdetLinInv]
        simp
      rw [hdet_abs]
    _ = Real.sqrt H.det * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
      rw [hdetBabs]

namespace AffineEllipsoid

/-- The ellipsoid `E(H, y)` has maximum volume in `Ek` when its shape matrix `H` is positive
definite, it lies in `Ek`, and its Lebesgue volume is at least that of every positive-definite
ellipsoid contained in `Ek`, with competitors allowed to have any center. -/
structure IsMaxVolumeInscribed
    (Ek : Set (EuclideanSpace ℝ (Fin n))) (H : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The candidate ellipsoid has positive-definite shape matrix. -/
  posDef : H.PosDef
  /-- The candidate ellipsoid lies inside the ambient set `Ek`. -/
  subset : E(H, y) ⊆ Ek
  /-- Every positive-definite ellipsoid contained in `Ek) has volume at most that of the candidate. -/
  volume_maximal {H' : Matrix (Fin n) (Fin n) ℝ} {y' : EuclideanSpace ℝ (Fin n)}
      (hH' : H'.PosDef) (hsubset : E(H', y') ⊆ Ek) :
    volume (E(H', y')) ≤ volume (E(H, y))

/-- A point `y` is a maximum-volume ellipsoid center in `Ek` if some positive-definite
ellipsoid centered at `y` has maximum volume among the positive-definite ellipsoids in `Ek`. -/
@[expose] def IsMaxVolumeCenter (Ek : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℝ, IsMaxVolumeInscribed Ek H y

/-- A point `y` is a maximum-volume ellipsoid center in `Ek` exactly when some shape matrix
`H` makes `E(H, y)` a maximum-volume inscribed ellipsoid in `Ek`. -/
@[simp] theorem isMaxVolumeCenter_iff
    (Ek : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    IsMaxVolumeCenter Ek y ↔
      ∃ H : Matrix (Fin n) (Fin n) ℝ, IsMaxVolumeInscribed Ek H y :=
  Iff.rfl

end AffineEllipsoid

end

end
