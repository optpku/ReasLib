/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import ReasLib.Analysis.Convex.CrossPolytopeGeometry
import ReasLib.Analysis.Convex.FiniteCombination

/-!
# Coordinate ℓ₁ balls as cross-polytopes

In positive dimension, the closed coordinate ℓ₁ ball of nonnegative
radius `r` centered at `x₀` is the convex hull of the signed basis
vertices `x₀ ± r • eᵢ`. At positive radius every point of the ball has a
representation by nonnegative weights on these vertices summing to one.
At radius zero the ball consists of its center.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

open scoped BigOperators

namespace EuclideanSpace

variable {n : ℕ}

/-- A point lies in the closed coordinate `ℓ₁` ball of radius `r` about `x₀` exactly when
the sum of the absolute values of the coordinates of `x - x₀` is at most `r`. -/
public theorem mem_l1ClosedBall_iff_sum_norm_sub_le (x₀ x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    x ∈ (l1Seminorm n).closedBall x₀ r ↔ ∑ i, ‖(x - x₀) i‖ ≤ r := by
  rw [(l1Seminorm n).mem_closedBall, l1Seminorm_apply]

/-- For a nonnegative radius `r` and a coordinate `i`, both signed standard-basis
vertices `x₀ ± r • eᵢ` belong to the closed coordinate `ℓ₁` ball about `x₀`. -/
public theorem signedBasis_mem_l1ClosedBall
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 ≤ r) (i : Fin n) :
    x₀ + r • EuclideanSpace.single i (1 : ℝ) ∈ (l1Seminorm n).closedBall x₀ r ∧
      x₀ - r • EuclideanSpace.single i (1 : ℝ) ∈ (l1Seminorm n).closedBall x₀ r := by
  have hsingle : l1Seminorm n (EuclideanSpace.single i (1 : ℝ)) = 1 := by
    rw [l1Seminorm_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  have hscaled : l1Seminorm n (r • EuclideanSpace.single i (1 : ℝ)) = r := by
    rw [map_smul_eq_mul, hsingle, mul_one, Real.norm_of_nonneg hr]
  constructor
  · rw [(l1Seminorm n).mem_closedBall, add_sub_cancel_left, hscaled]
  · rw [(l1Seminorm n).mem_closedBall, sub_eq_add_neg x₀, add_sub_cancel_left,
      map_neg_eq_map, hscaled]

/-- The closed coordinate `ℓ₁` ball of radius zero consists precisely of its center. -/
public theorem mem_l1ClosedBall_zero_iff (x₀ x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (l1Seminorm n).closedBall x₀ 0 ↔ x = x₀ := by
  constructor
  · intro hx
    have hzero : l1Seminorm n (x - x₀) = 0 :=
      le_antisymm ((l1Seminorm n).mem_closedBall.mp hx) (apply_nonneg _ _)
    exact sub_eq_zero.mp ((l1Seminorm_isNorm n).eq_zero_of_map_eq_zero hzero)
  · rintro rfl
    exact (l1Seminorm n).mem_closedBall_self le_rfl

open scoped Pointwise in
/-- In positive dimension, the closed coordinate `ℓ₁` ball of nonnegative radius `r`
about `x₀` is the convex hull of the signed standard-basis vertices `x₀ ± r • eᵢ`. -/
public theorem l1ClosedBall_eq_convexHull_signedBasis
    (hn : 0 < n) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 ≤ r) :
    (l1Seminorm n).closedBall x₀ r =
      convexHull ℝ
        (Set.range (fun i : Fin n ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ)) ∪
          Set.range (fun i : Fin n ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ))) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  have hunit : (l1Seminorm n).closedBall 0 1 = e '' octahedron n := by
    ext x
    rw [mem_l1ClosedBall_iff_sum_norm_sub_le]
    constructor
    · intro hx
      refine ⟨e.symm x, mem_octahedron_iff.mpr ?_, e.apply_symm_apply x⟩
      change (∑ i, |x i|) ≤ 1
      simpa only [sub_zero, Real.norm_eq_abs] using hx
    · rintro ⟨y, hy, rfl⟩
      change (∑ i, ‖((WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) - 0) i‖) ≤ 1
      simpa only [sub_zero, Real.norm_eq_abs, PiLp.toLp_apply] using (mem_octahedron_iff.mp hy)
  have htranslate :
      x₀ +ᵥ (l1Seminorm n).closedBall 0 r = (l1Seminorm n).closedBall x₀ r := by
    simpa only [vadd_eq_add, add_zero] using
      (l1Seminorm n).vadd_closedBall (x := x₀) (y := 0) (r := r)
  have himage : e '' convexHull ℝ (CrossPolytope.vertices n) =
      convexHull ℝ (e '' CrossPolytope.vertices n) :=
    e.toLinearMap.image_convexHull _
  calc
    (l1Seminorm n).closedBall x₀ r
        = x₀ +ᵥ (r • (e '' convexHull ℝ (CrossPolytope.vertices n))) := by
      rw [← htranslate, (l1Seminorm n).closedBall_zero_eq_smul_unitBall hr, hunit,
        octahedron_eq_convexHull_vertices hn]
    _ = convexHull ℝ (x₀ +ᵥ (r • (e '' CrossPolytope.vertices n))) := by
      rw [himage, convexHull_vadd, convexHull_smul]
    _ = _ := by
      congr 1
      have hsingle (i : Fin n) : e (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := rfl
      change (fun y ↦ x₀ + y) '' ((fun y ↦ r • y) '' (e '' CrossPolytope.vertices n)) = _
      simp only [CrossPolytope.vertices, Set.image_union, ← Set.range_comp',
        map_neg, hsingle, smul_neg, ← sub_eq_add_neg]

/-- In positive dimension, a point in a positive-radius closed coordinate `ℓ₁` ball is a
weighted sum of the signed standard-basis vertices indexed by `Fin n ⊕ Fin n`, with
nonnegative weights of total mass one. -/
public theorem exists_signedBasis_weights_of_mem_l1ClosedBall
    (hn : 0 < n) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hr_pos : 0 < r) (hx : x ∈ (l1Seminorm n).closedBall x₀ r) :
    ∃ w : (Fin n ⊕ Fin n) → ℝ,
      (∀ s, 0 ≤ w s) ∧
      (∑ s, w s = 1) ∧
      (∀ s,
        Sum.elim (fun i ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ))
            (fun i ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ)) s ∈
          Set.range (fun i : Fin n ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ)) ∪
            Set.range (fun i : Fin n ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ))) ∧
      (∑ s, w s • Sum.elim (fun i ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ))
        (fun i ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ)) s = x) := by
  let vertex : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun i ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ))
      (fun i ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ))
  have hrange : Set.range vertex =
      Set.range (fun i : Fin n ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ)) ∪
        Set.range (fun i : Fin n ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ)) :=
    Set.Sum.elim_range _ _
  rw [l1ClosedBall_eq_convexHull_signedBasis hn x₀ r hr_pos.le, ← hrange] at hx
  obtain ⟨w, hw_nonneg, hw_sum, hwx⟩ :=
    mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hx
  refine ⟨w, hw_nonneg, hw_sum, fun s ↦ ?_, hwx.symm⟩
  rw [← hrange]
  exact ⟨s, rfl⟩

end EuclideanSpace
