/-
Copyright (c) 2024 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Hull

/-!
# Signed combinations in a symmetric convex hull

A finite signed combination lies in the convex hull of the given
vectors and their negatives when the sum of the absolute coefficients
is at most one. For a nonempty family the hull contains the origin,
which can carry the unused weight in the convex combination.
-/

public section
open Set BigOperators
open scoped Pointwise
/-- An absolute-coefficient-bounded finite sum belongs to the symmetric vertex hull.
The nonempty index condition matters: the convex hull of no vertices is empty. -/
theorem sum_mem_convexHull_range_union_neg_of_sum_abs_le_one {ι E : Type*}
    [Fintype ι] [Nonempty ι] [AddCommGroup E] [Module ℝ E]
    (a : ι → ℝ) (v : ι → E) (ha : ∑ i, |a i| ≤ 1) :
    (∑ i, a i • v i) ∈ convexHull ℝ (range v ∪ -range v) := by
  classical
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let H := convexHull ℝ (range v ∪ -range v)
  have hc : Convex ℝ H := convex_convexHull ℝ _
  have hv (i : ι) : v i ∈ H := subset_convexHull ℝ _ (Or.inl (mem_range_self i))
  have hneg (i : ι) : -v i ∈ H :=
    subset_convexHull ℝ _ (Or.inr (Set.neg_mem_neg.mpr (mem_range_self i)))
  have hz : (0 : E) ∈ H := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    simpa only [midpoint_self_neg] using hc.midpoint_mem (hv i) (hneg i)
  let A := ∑ i, |a i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun i hi => abs_nonneg _
  by_cases hzero : A = 0
  · have hall : ∀ i, a i = 0 := by
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => abs_nonneg (a j))).mp hzero i (Finset.mem_univ i)
      exact abs_eq_zero.mp h
    simpa only [hall,zero_smul,Finset.sum_const_zero] using hz
  · have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm hzero)
    let z := fun i => if a i < 0 then -v i else v i
    have hzi (i : ι) : z i ∈ H := by
      dsimp only [z]
      split_ifs <;> first | exact hneg i | exact hv i
    have hterm (i : ι) : |a i| • z i = a i • v i := by
      dsimp only [z]
      split_ifs with hi
      · rw [abs_of_neg hi,smul_neg,neg_smul,neg_neg]
      · rw [abs_of_nonneg (le_of_not_gt hi)]
    have hcenter := hc.centerMass_mem (t := Finset.univ) (w := fun i => |a i|) (z := z)
      (fun i hi => abs_nonneg _) hpos (fun i hi => hzi i)
    have hm : A⁻¹ • (∑ i, a i • v i) ∈ H := by
      simpa only [Finset.centerMass,hterm] using hcenter
    have hback := hc.smul_mem_of_zero_mem hz hm (show A ∈ Icc (0 : ℝ) 1 from ⟨hA,ha⟩)
    simpa only [smul_smul,mul_inv_cancel₀ hzero,one_smul] using hback
