/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import ReasLib.Analysis.Convolution.ProductMollifier
public import ReasLib.MeasureTheory.Function.LpSeminorm

/-!
# Extended L² convergence of product mollification

For measures finite on compact sets, compactly supported continuous functions are approximated
in the extended L² seminorm by product mollification. For C¹ functions the same holds for
their Fréchet derivatives in operator norm.
-/

public section

open MeasureTheory Filter Topology
open scoped Convolution Topology

namespace GaussianSobolev

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma exists_compact_tsupport_mollify_subset (hg : HasCompactSupport g) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ tsupport g ⊆ K ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), tsupport (mollify ε g) ⊆ K := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hg.isCompact.isBounded
  have hs : tsupport g ⊆ Metric.closedBall 0 (max r 0) :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  refine ⟨Metric.closedBall 0 (max r 0 + Real.sqrt n), isCompact_closedBall _ _, ?_, ?_⟩
  · exact hs.trans (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have hOne : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hOne] with ε hε hsmall
  exact (tsupport_mollify_subset_closedBall (le_max_right _ _) hs hε).trans
    (Metric.closedBall_subset_closedBall (add_le_add_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmall.le (Real.sqrt_nonneg n)) _))

private lemma support_sub_subset_of_tsupport_subset
    {F : Type*} [AddGroup F] {f g : EuclideanSpace ℝ (Fin n) → F}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) :
    Function.support (f - g) ⊆ K := by
  refine Function.support_subset_iff'.2 fun x hx => ?_
  have hf0 : f x = 0 := Function.notMem_support.mp fun h => hx (hf (subset_closure h))
  have hg0 : g x = 0 := Function.notMem_support.mp fun h => hx (hg (subset_closure h))
  simp [hf0, hg0]

/-- Product mollification of a continuous compactly supported function converges in the
extended L² seminorm for any measure finite on compact sets, as the scale tends to zero
from above. -/
lemma tendsto_eLpNorm_mollify_sub
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasureOnCompacts μ]
    (hg : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun ε => eLpNorm (mollify ε g - g) 2 μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨K, hK, hs, hm⟩ := exists_compact_tsupport_mollify_subset hg_supp
  refine tendsto_eLpNorm_sub_of_tendstoUniformlyOn (μ := μ) hK.measure_lt_top
    (mollify_tendsto_uniformly_on_compact hK hg)
    (hm.mono fun _ h => support_sub_subset_of_tsupport_subset h hs) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (mollify_smooth hg.locallyIntegrable hε).continuous.aestronglyMeasurable.sub
    hg.aestronglyMeasurable

/-- The Fréchet derivatives of the product mollifications of a compactly supported `C¹`
function converge in the extended L² seminorm defined by the operator norm, for any
measure finite on compact sets and as the scale tends to zero from above. -/
lemma tendsto_eLpNorm_fderiv_mollify_sub
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasureOnCompacts μ]
    (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun ε => eLpNorm (fderiv ℝ (mollify ε g) - fderiv ℝ g) 2 μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨K, hK, hs, hm⟩ := exists_compact_tsupport_mollify_subset hg_supp
  have hApprox := stdMollifierPi_convolution_tendstoUniformlyOn hK (hg.continuous_fderiv one_ne_zero)
  have hEq : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      (stdMollifierPi n ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ g) =
        fderiv ℝ (mollify ε g) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (fderiv_mollify_eq_convolution hε hg hg_supp).symm
  refine tendsto_eLpNorm_sub_of_tendstoUniformlyOn (μ := μ) hK.measure_lt_top
    (hApprox.congr (hEq.mono fun _ h x _ => congrFun h x))
    (hm.mono fun _ h => support_sub_subset_of_tsupport_subset
      ((tsupport_fderiv_subset ℝ).trans h) ((tsupport_fderiv_subset ℝ).trans hs)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ((mollify_smooth hg.continuous.locallyIntegrable hε).continuous_fderiv
    (by simp)).aestronglyMeasurable.sub
    (hg.continuous_fderiv one_ne_zero).aestronglyMeasurable

end GaussianSobolev
