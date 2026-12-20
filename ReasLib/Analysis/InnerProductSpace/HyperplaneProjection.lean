/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Projection
public import ReasLib.Analysis.InnerProductSpace.Hyperplane
public import Mathlib.Tactic.Linarith

/-!
# Metric projections under shifts normal to a hyperplane

Shifting a point along the normal of an affine hyperplane preserves the ordering of
its distances to points on the hyperplane. Consequently the set of nearest points
in any subset of the hyperplane is unchanged by such a shift.

If the shifted point has nearest points in a set and all of them lie in the
hyperplane, they are exactly the nearest points to the original point in the
intersection. A coordinate version uses the Euclidean norm on real tuples.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
-/

@[expose] public section

noncomputable section

open WithLp

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_le_norm_sub_smul_iff_of_mem_hyperplane
    {a : E} {b μ : ℝ} {x y z : E}
    (hy : y ∈ (hyperplane a b : Set E))
    (hz : z ∈ (hyperplane a b : Set E)) :
    ‖y - x‖ ≤ ‖z - x‖ ↔ ‖y - (x - μ • a)‖ ≤ ‖z - (x - μ • a)‖ := by
  have hy_inner : inner ℝ y a = b := by
    simpa [real_inner_comm] using (mem_hyperplane_iff a b y).mp hy
  have hz_inner : inner ℝ z a = b := by
    simpa [real_inner_comm] using (mem_hyperplane_iff a b z).mp hz
  have hy_shift :
      ‖y - (x - μ • a)‖ * ‖y - (x - μ • a)‖ =
        ‖y - x‖ * ‖y - x‖ +
          (2 * μ * b + (‖x - μ • a‖ * ‖x - μ • a‖ - ‖x‖ * ‖x‖)) := by
    have hyx := norm_sub_mul_self_real y x
    rw [norm_sub_mul_self_real]
    simp [hy_inner, inner_sub_right, real_inner_smul_right]
    nlinarith [hyx]
  have hz_shift :
      ‖z - (x - μ • a)‖ * ‖z - (x - μ • a)‖ =
        ‖z - x‖ * ‖z - x‖ +
          (2 * μ * b + (‖x - μ • a‖ * ‖x - μ • a‖ - ‖x‖ * ‖x‖)) := by
    have hzx := norm_sub_mul_self_real z x
    rw [norm_sub_mul_self_real]
    simp [hz_inner, inner_sub_right, real_inner_smul_right]
    nlinarith [hzx]
  constructor <;> intro h
  · have hsq : ‖y - x‖ * ‖y - x‖ ≤ ‖z - x‖ * ‖z - x‖ := by
      nlinarith [h, norm_nonneg (y - x), norm_nonneg (z - x)]
    have hsq_shift :
        ‖y - (x - μ • a)‖ * ‖y - (x - μ • a)‖ ≤
          ‖z - (x - μ • a)‖ * ‖z - (x - μ • a)‖ := by
      nlinarith [hsq, hy_shift, hz_shift]
    nlinarith [hsq_shift, norm_nonneg (y - (x - μ • a)), norm_nonneg (z - (x - μ • a))]
  · have hsq :
        ‖y - (x - μ • a)‖ * ‖y - (x - μ • a)‖ ≤
          ‖z - (x - μ • a)‖ * ‖z - (x - μ • a)‖ := by
      nlinarith [h, norm_nonneg (y - (x - μ • a)), norm_nonneg (z - (x - μ • a))]
    have hsq_unshift : ‖y - x‖ * ‖y - x‖ ≤ ‖z - x‖ * ‖z - x‖ := by
      nlinarith [hsq, hy_shift, hz_shift]
    nlinarith [hsq_unshift, norm_nonneg (y - x), norm_nonneg (z - x)]

/-- Translating a point along the normal of a hyperplane does not change its projection set
onto any subset `D` of that hyperplane. -/
lemma projection_mapping_eq_shifted_projection_mapping_of_subset_hyperplane
    (a : E) (b : ℝ) (D : Set E) (x : E) (μ : ℝ)
    (hD : D ⊆ (hyperplane a b : Set E)) :
    P[D] x = P[D] (x - μ • a) := by
  exact
    projection_mapping_eq_of_pairwise_norm_comparison D x (x - μ • a)
      fun hy hz ↦ norm_le_norm_sub_smul_iff_of_mem_hyperplane (hD hy) (hD hz)

-- Every shifted minimizer on `C` already lies on the affine hyperplane, so it is feasible
-- for the intersection. No other point in the intersection improves on the shifted minimum;
-- normal-shift invariance then identifies the projection sets for the original point.
/-- If the shifted projection onto `C` is nonempty and lies entirely in `hyperplane a b`,
then projecting `x` onto the hyperplane intersection equals projecting `x - μ • a` onto `C`. -/
theorem projection_mapping_hyperplane_inter_eq_shifted_projection_mapping
    (a : E) (b : ℝ) (C : Set E) (x : E) (μ : ℝ)
    (hproj_nonempty : (P[C] (x - μ • a)).Nonempty)
    (hμ : P[C] (x - μ • a) ⊆ (hyperplane a b : Set E)) :
    P[((hyperplane a b : Set E) ∩ C)] x =
      P[C] (x - μ • a) := by
  calc
    P[((hyperplane a b : Set E) ∩ C)] x =
        P[((hyperplane a b : Set E) ∩ C)] (x - μ • a) := by
      exact
        projection_mapping_eq_shifted_projection_mapping_of_subset_hyperplane
          a b (((hyperplane a b : Set E) ∩ C)) x μ fun _ hy ↦ hy.1
    _ = P[C] (x - μ • a) := by
      simpa [Set.inter_comm] using
        projection_mapping_inter_eq_of_projection_mapping_subset
          C (hyperplane a b : Set E) (x - μ • a) hproj_nonempty hμ

end

section

variable {ι : Type*} [Fintype ι]

/-- If the shifted Euclidean projection onto the pullback of `C` is nonempty and lies in
the coordinate hyperplane, then projecting `x` onto the pulled-back intersection equals projecting
`x - μ • toLp 2 a` onto the pullback of `C`. The coordinate constraints are transported along
`ofLp`, while all distances use the Euclidean `L²` norm. -/
theorem projection_mapping_coordinateHyperplane_inter_eq_shifted
    (a : (ι → ℝ)) (b : ℝ) (C : Set (ι → ℝ)) (x : (EuclideanSpace ℝ ι)) (μ : ℝ)
    (hproj_nonempty : (P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' C)] (x - μ • toLp 2 a)).Nonempty)
    (hμ : P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' C)] (x - μ • toLp 2 a) ⊆
      ((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' coordinateHyperplane a b)) :
    P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' (coordinateHyperplane a b ∩ C))] x =
      P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' C)] (x - μ • toLp 2 a) := by
  have hμ' :
      P[((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' C)] (x - μ • toLp 2 a) ⊆
        (hyperplane (toLp 2 a) b : Set (EuclideanSpace ℝ ι)) := by
    -- Rewrite the coordinate hyperplane pullback into the intrinsic hyperplane owner.
    simpa [preimage_coordinateHyperplane_eq_hyperplane] using hμ
  -- After the transport rewrite, the result is exactly the intrinsic hyperplane theorem.
  simpa [Set.preimage_inter, preimage_coordinateHyperplane_eq_hyperplane] using
    projection_mapping_hyperplane_inter_eq_shifted_projection_mapping
      (toLp 2 a) b ((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' C) x μ hproj_nonempty hμ'

end
