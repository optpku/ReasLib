/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Yifan Bai, Chenyi Li
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public section
open Set
/-- A KL desingularizing function on a real interval. Positivity of the radius is
an assumption on the KL neighborhood, rather than part of this predicate. -/
@[expose] def IsKLDesingularizer (φ : ℝ → ℝ) (η : ℝ) : Prop :=
  ConcaveOn ℝ (Ico 0 η) φ ∧ φ 0 = 0 ∧ ContDiffOn ℝ 1 φ (Ioo 0 η) ∧
    ContinuousAt φ 0 ∧ ∀ t ∈ Ioo 0 η, 0 < deriv φ t
/-- Desingularizers are strictly positive at positive arguments in their interval. -/
theorem IsKLDesingularizer.pos {φ : ℝ → ℝ} {η t : ℝ}
    (h : IsKLDesingularizer φ η) (ht : t ∈ Ioo 0 η) : 0 < φ t := by
  have hc : ContinuousOn φ (Icc 0 t) := by
    intro y hy
    by_cases hy0 : y = 0
    · simpa only [hy0] using h.2.2.2.1.continuousWithinAt
    · have hmem : y ∈ Ioo 0 η := ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0),hy.2.trans_lt ht.2⟩
      exact (h.2.2.1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)).continuousWithinAt
  have hm := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) t) hc
    (fun y hy => h.2.2.2.2 y (by rw [interior_Icc] at hy; exact ⟨hy.1,hy.2.trans ht.2⟩))
  simpa only [h.2.1] using hm (by simp [ht.1.le]) (by simp [ht.1.le]) ht.1
/-- A positive linear function is a desingularizer for any radius. -/
theorem IsKLDesingularizer.linear {a : ℝ} (ha : 0 < a) (η : ℝ) :
    IsKLDesingularizer (fun t => a*t) η := by
  refine ⟨?_,by simp,?_,?_,?_⟩
  · refine ⟨convex_Ico _ _,?_⟩
    intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul]
    nlinarith
  · exact (contDiff_const.mul contDiff_id).contDiffOn
  · exact continuous_const.continuousAt.mul continuous_id.continuousAt
  · intro t ht
    simpa only [deriv_const_mul_id] using ha

/-- Positive multiples of powers with exponent in `(0,1]` are KL desingularizers.
Only the positive interval is differentiated; continuity at zero follows from
the strictly positive exponent. -/
theorem IsKLDesingularizer.rpow {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hq1 : q ≤ 1)
    (η : ℝ) : IsKLDesingularizer (fun t : ℝ => a*t^q) η := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ((Real.concaveOn_rpow hq.le hq1).smul ha.le).subset
      (fun _ ht => ht.1) (convex_Ico _ _)
  · simp [Real.zero_rpow hq.ne']
  · intro t ht
    exact (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne ht.1.ne')).contDiffWithinAt
  · exact continuous_const.continuousAt.mul
      (continuousAt_id.rpow_const (Or.inr hq.le))
  · intro t ht
    rw [deriv_const_mul _ (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).differentiableAt,
      Real.deriv_rpow_const]
    exact mul_pos ha (mul_pos hq (Real.rpow_pos_of_pos ht.1 _))
