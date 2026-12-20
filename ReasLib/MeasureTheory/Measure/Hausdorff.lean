/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Comparison of Euclidean Hausdorff image measures

Pairwise distance bounds compare the measures of parameterized images.
In the source dimension, Lipschitz maps send volume-null sets to Hausdorff-null sets.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Compare the source-dimensional Euclidean Hausdorff measures of two images
using a pairwise distance bound and injectivity of the reference parameterization `g` on `s`. -/
lemma MeasureTheory.euclideanHausdorffMeasure_image_le_of_dist_le {n m : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {s : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    (hg : InjOn g s)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ K * ‖g x - g y‖) :
    Measure.euclideanHausdorffMeasure n (f '' s) ≤
      (K : ℝ≥0∞) ^ n * Measure.euclideanHausdorffMeasure n (g '' s) := by
  classical
  let k := f ∘ Function.invFunOn g s
  have hk : LipschitzOnWith K k (g '' s) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa [k, hg.leftInvOn_invFunOn hx, hg.leftInvOn_invFunOn hy] using h x hx y hy
  have himage : k '' (g '' s) = f '' s := by
    rw [image_comp, hg.invFunOn_image (Subset.refl s)]
  have hh := hk.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity)
  rw [himage] at hh
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  simpa only [ENNReal.rpow_natCast, ENNReal.smul_def, smul_eq_mul, mul_assoc,
    mul_left_comm] using
    mul_le_mul_right hh
      (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (Measure.hausdorffMeasure (n : ℝ)))

/-- Lipschitz images of Lebesgue null sets have zero area in the source dimension. -/
lemma LipschitzOnWith.euclideanHausdorffMeasure_image_eq_zero_of_volume_eq_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {s : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hs : volume s = 0) :
    Measure.euclideanHausdorffMeasure n (f '' s) = 0 := by
  have hh := hf.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity)
  have hscale := mul_le_mul_right hh
    (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (Measure.hausdorffMeasure (n : ℝ)))
  have hzero : Measure.euclideanHausdorffMeasure n s = 0 := by
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul] at hzero ⊢
  apply le_antisymm _ (by positivity)
  calc
    _ ≤ (K : ℝ≥0∞) ^ n *
        ((Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (Measure.hausdorffMeasure (n : ℝ)) : ℝ≥0∞) *
            Measure.hausdorffMeasure (n : ℝ) s) := by
      simpa only [ENNReal.rpow_natCast, mul_assoc, mul_left_comm] using hscale
    _ = 0 := by rw [hzero, mul_zero]
