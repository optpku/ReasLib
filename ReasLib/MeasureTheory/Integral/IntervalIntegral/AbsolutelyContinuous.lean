/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Absolute continuity of vector-valued primitives
-/

public section

open Filter Set MeasureTheory intervalIntegral

variable {E F : Type*} {a b c : ℝ}

namespace AbsolutelyContinuousOnInterval

/-- Absolute continuity passes to a curve with smaller increments. -/
theorem of_dist_le [PseudoMetricSpace E] [PseudoMetricSpace F] {f : ℝ → E} {g : ℝ → F}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (g x) (g y) ≤ dist (f x) (f y)) :
    AbsolutelyContinuousOnInterval g a b := by
  refine squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ hf
  rw [eventually_inf_principal]
  filter_upwards with (n, I) h
  exact Finset.sum_le_sum fun i hi => hg _ (h.left i hi).left _ (h.left i hi).right

theorem norm_sq [SeminormedAddCommGroup E] {f : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => ‖f x‖ ^ 2) a b := by
  have h := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hf
  simpa only [sq] using! h.mul h

end AbsolutelyContinuousOnInterval

/-- Integrate the norm first to reduce to the scalar fundamental theorem. -/
theorem IntervalIntegrable.absolutelyContinuousOnInterval_integral
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ s in c..x, f s) a b := by
  apply (hf.norm.absolutelyContinuousOnInterval_intervalIntegral hc).of_dist_le
  intro x hx y hy
  have h₁ := hf.mono_set (c := c) (d := x) (uIcc_subset_Icc hc hx)
  have h₂ := hf.mono_set (c := c) (d := y) (uIcc_subset_Icc hc hy)
  rw [dist_eq_norm, Real.dist_eq, integral_interval_sub_left h₁ h₂,
    integral_interval_sub_left h₁.norm h₂.norm]
  exact norm_integral_le_abs_integral_norm

/-- Almost everywhere equality on a closed interval gives equal integrals
between any two points of the interval, in either order. -/
theorem Filter.EventuallyEq.intervalIntegral_eq_of_mem_Icc
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {μ : Measure ℝ} {x y : ℝ}
    (h : f =ᵐ[μ.restrict (Icc a b)] g) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (∫ t in x..y, f t ∂μ) = ∫ t in x..y, g t ∂μ :=
  integral_congr_ae_restrict (h.filter_mono (ae_mono
    (Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy)) le_rfl)))
