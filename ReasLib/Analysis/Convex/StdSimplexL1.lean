/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Tactic.NormNum
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# The standard simplex in the ℓ¹ norm

Points of the standard simplex have ℓ¹ norm one. The file computes the
midpoint and ℓ¹ displacement of two distinct vertices. For arbitrary
simplex points, it bounds the squared ℓ¹ displacement by the sum of squared
coordinate displacements divided by the corresponding coordinates at an
interior point of the segment. The sum runs over the union of the endpoint
supports, where these denominators are positive.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 5.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- Every point of the standard simplex has norm one in the canonical `WithLp 1` model. -/
@[simp] theorem l1_norm_eq_one_of_mem_stdSimplex {x : WithLp 1 (Fin n → ℝ)} (hx : x ∈ Set.preimage
      (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n))) :
    ‖x‖ = 1 := by
  rw [PiLp.norm_eq_of_L1]
  have hxSimplex : WithLp.ofLp x ∈ (standardSimplex ℝ (Fin n)) := hx
  calc
    ∑ i : Fin n, ‖WithLp.ofLp x i‖ = ∑ i : Fin n, |WithLp.ofLp x i| := by
      simp [Real.norm_eq_abs]
    _ = ∑ i : Fin n, WithLp.ofLp x i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [abs_of_nonneg]
      exact (mem_Icc_of_mem_standardSimplex hxSimplex i).1
    _ = 1 := by
      simpa using hxSimplex.2

/-- Every point of the standard simplex has squared norm one in the canonical `WithLp 1` model. -/
@[simp] theorem l1_norm_sq_eq_one_of_mem_stdSimplex {x : WithLp 1 (Fin n → ℝ)} (hx : x ∈ Set.preimage
      (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n))) :
    ‖x‖ ^ (2 : ℕ) = 1 := by
  rw [l1_norm_eq_one_of_mem_stdSimplex hx]
  norm_num

/-- The midpoint of two distinct coordinate vertices has coordinate `1 / 2` at each vertex and zero
elsewhere. -/
lemma twoVertexMidpoint_apply
    (i0 i1 : Fin n) (h01 : i0 ≠ i1) (i : Fin n) :
    (((1 / 2 : ℝ) • (PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) +
        (1 / 2 : ℝ) • (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))) i) =
      if i = i0 ∨ i = i1 then (1 / 2 : ℝ) else 0 := by
  by_cases hi0 : i = i0
  · subst hi0
    simp [h01]
  · by_cases hi1 : i = i1
    · subst hi1
      simp [hi0]
    · simp [hi0, hi1]

/-- The difference of two distinct coordinate vertices has coordinates `1`, `-1`, and zero on the
respective support cases. -/
lemma twoVertexDifference_apply
    (i0 i1 : Fin n) (h01 : i0 ≠ i1) (i : Fin n) :
    (((PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) - (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))) i) =
      if i = i0 then 1 else if i = i1 then (-1 : ℝ) else 0 := by
  by_cases hi0 : i = i0
  · subst hi0
    simp [h01]
  · by_cases hi1 : i = i1
    · subst hi1
      simp [hi0]
    · simp [hi0, hi1]

/-- The L1 distance between two distinct coordinate vertices is two. -/
lemma l1Norm_twoVertexDifference
    (i0 i1 : Fin n) (h01 : i0 ≠ i1) :
    ‖(PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) - (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))‖ = 2 := by
  let d : WithLp 1 (Fin n → ℝ) := (PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) - (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))
  rw [show
      ‖(PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) - (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))‖ = ‖d‖ by rfl]
  rw [PiLp.norm_eq_of_L1]
  have hsplit :
      (∑ j : Fin n, ‖d.ofLp j‖) =
        Finset.sum (Finset.univ.erase i0) (fun j ↦ ‖d.ofLp j‖) + ‖d.ofLp i0‖ := by
    exact
      (Finset.sum_erase_add
        (s := Finset.univ) (a := i0)
        (f := fun j : Fin n ↦ ‖d.ofLp j‖)
        (Finset.mem_univ i0)).symm
  rw [hsplit]
  rw [Finset.sum_eq_single_of_mem i1]
  · have hi0 : d i0 = 1 := by
      dsimp [d]
      simp [h01]
    have hi1 : d i1 = (-1 : ℝ) := by
      dsimp [d]
      simp [h01]
    rw [hi0, hi1]
    norm_num
  · exact Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
  · intro j hj hjne
    have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
    have hj : d j = 0 := by
      have hcoord := twoVertexDifference_apply (n := n) i0 i1 h01 j
      rw [ite_eq_right hj0, ite_eq_right hjne] at hcoord
      exact hcoord
    simp [hj]

/-- If two coordinates of standard simplex points sum to zero, both coordinates vanish. -/
lemma simplexCoords_eq_zero_of_add_eq_zero
    {x y : Fin n → ℝ} (hx : x ∈ (standardSimplex ℝ (Fin n))) (hy : y ∈ (standardSimplex ℝ (Fin n))) {i : Fin n}
    (hxy : x i + y i = 0) : x i = 0 ∧ y i = 0 := by
  -- Each simplex coordinate is nonnegative, so a zero sum forces both summands to vanish.
  have hx_nonneg : 0 ≤ x i := (mem_Icc_of_mem_standardSimplex hx i).1
  have hy_nonneg : 0 ≤ y i := (mem_Icc_of_mem_standardSimplex hy i).1
  constructor <;> linarith

/-- The active support of a segment between standard simplex points has total affine coordinate mass one for every real parameter. -/
lemma segmentSupportSum_eq_one
    {x y : Fin n → ℝ} (hx : x ∈ (standardSimplex ℝ (Fin n))) (hy : y ∈ (standardSimplex ℝ (Fin n))) (t : ℝ) :
    Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
      (fun i ↦ (1 - t) * x i + t * y i) = 1 := by
  -- Split `Finset.univ` into the active support and its zero complement.
  have hfull :
      ∑ i : Fin n, ((1 - t) * x i + t * y i) = 1 := by
    calc
      ∑ i : Fin n, ((1 - t) * x i + t * y i)
          = (1 - t) * ∑ i : Fin n, x i + t * ∑ i : Fin n, y i := by
              simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ = (1 - t) * 1 + t * 1 := by rw [hx.2, hy.2]
      _ = 1 := by ring
  have hzero :
      Finset.sum (Finset.univ.filter (fun i ↦ ¬ (x i + y i ≠ 0)))
        (fun i ↦ (1 - t) * x i + t * y i) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hxy : x i + y i = 0 := by
      simpa using (Finset.mem_filter.mp hi).2
    rcases simplexCoords_eq_zero_of_add_eq_zero hx hy hxy with ⟨hx0, hy0⟩
    simp [hx0, hy0]
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ) (p := fun i : Fin n ↦ x i + y i ≠ 0)
      (f := fun i : Fin n ↦ ((1 - t) * x i + t * y i))
  rw [hzero, add_zero] at hsplit
  simpa using hsplit.trans hfull

/-- Every coordinate in the active support of a segment between standard simplex points is positive at interior parameters. -/
lemma segmentCoordinate_pos_of_mem_support
    {x y : Fin n → ℝ} (hx : x ∈ (standardSimplex ℝ (Fin n))) (hy : y ∈ (standardSimplex ℝ (Fin n))) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {i : Fin n}
    (hi : i ∈ Finset.univ.filter (fun j ↦ x j + y j ≠ 0)) :
    0 < (1 - t) * x i + t * y i := by
  have hx_nonneg : 0 ≤ x i := (mem_Icc_of_mem_standardSimplex hx i).1
  have hy_nonneg : 0 ≤ y i := (mem_Icc_of_mem_standardSimplex hy i).1
  have hti : 0 < t := ht.1
  have hone_sub_t : 0 < 1 - t := by linarith [ht.2]
  have hsum_ne : x i + y i ≠ 0 := by
    simpa using (Finset.mem_filter.mp hi).2
  by_cases hx0 : x i = 0
  · have hy0 : y i ≠ 0 := by
      intro hy0
      exact hsum_ne (by simp [hx0, hy0])
    have hy_pos : 0 < y i := lt_of_le_of_ne hy_nonneg (Ne.symm hy0)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg hone_sub_t.le hx_nonneg)
      (mul_pos hti hy_pos)
  · have hx_pos : 0 < x i := lt_of_le_of_ne hx_nonneg (Ne.symm hx0)
    exact add_pos_of_pos_of_nonneg
      (mul_pos hone_sub_t hx_pos)
      (mul_nonneg hti.le hy_nonneg)

/-- The squared L1 displacement between standard simplex points is bounded by the reciprocal-coordinate quadratic form along their segment. -/
lemma weightedL1Square_le_segmentReciprocalForm
    {x y : Fin n → ℝ} (hx : x ∈ (standardSimplex ℝ (Fin n))) (hy : y ∈ (standardSimplex ℝ (Fin n))) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ i : Fin n, |y i - x i|) ^ (2 : ℕ) ≤
      Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
        (fun i ↦ |y i - x i| ^ (2 : ℕ) / ((1 - t) * x i + t * y i)) := by
  set s : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i + y i ≠ 0) with hs
  have hs_pos :
      ∀ i ∈ s, 0 < ((1 - t) * x i + t * y i) := by
    intro i hi
    simpa [hs] using segmentCoordinate_pos_of_mem_support hx hy ht hi
  have hs_abs :
      Finset.sum s (fun i ↦ |y i - x i|) = ∑ i : Fin n, |y i - x i| := by
    have hzero :
        Finset.sum (Finset.univ.filter (fun i ↦ ¬ (x i + y i ≠ 0)))
          (fun i ↦ |y i - x i|) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      have hxy : x i + y i = 0 := by
        simpa using (Finset.mem_filter.mp hi).2
      rcases simplexCoords_eq_zero_of_add_eq_zero hx hy hxy with ⟨hx0, hy0⟩
      simp [hx0, hy0]
    have hsplit :=
      Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ) (p := fun i : Fin n ↦ x i + y i ≠ 0)
        (f := fun i : Fin n ↦ |y i - x i|)
    rw [hzero, add_zero] at hsplit
    simpa [hs] using hsplit
  have hs_sum :
      Finset.sum s (fun i ↦ ((1 - t) * x i + t * y i)) = 1 := by
    simpa [hs] using segmentSupportSum_eq_one hx hy t
  have hsq :
      (Finset.sum s (fun i ↦ |y i - x i|)) ^ (2 : ℕ) /
          Finset.sum s (fun i ↦ ((1 - t) * x i + t * y i)) ≤
        Finset.sum s (fun i ↦ |y i - x i| ^ (2 : ℕ) / ((1 - t) * x i + t * y i)) := by
    exact
      Finset.sq_sum_div_le_sum_sq_div
        (s := s) (f := fun i ↦ |y i - x i|) hs_pos
  rw [hs_sum, div_one, hs_abs] at hsq
  simpa [hs] using hsq
