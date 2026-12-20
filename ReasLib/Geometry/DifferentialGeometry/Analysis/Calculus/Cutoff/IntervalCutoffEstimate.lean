/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.SpecialFunctions.SmoothTransition.Interval

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_uniform_smooth_interval_step :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ), a < b →
      ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Monotone β ∧
        (∀ t, 0 ≤ β t ∧ β t ≤ 1) ∧
        (∀ t, t ≤ a → β t = 0) ∧ (∀ t, b ≤ t → β t = 1) ∧
        ∀ t, |deriv β t| ≤ C / (b - a) := by
  refine ⟨2, zero_lt_two, fun a b hab => ⟨Real.smoothStep a b,
    Real.smoothStep.contDiff a b, Real.smoothStep.monotone hab, Real.smoothStep.mem_Icc a b,
    fun _ => Real.smoothStep.eq_zero hab, fun _ => Real.smoothStep.eq_one hab, ?_⟩⟩
  intro t
  rw [(Real.smoothStep.hasDerivAt a b t).deriv, abs_of_nonneg (Real.smoothPulse.nonneg hab t)]
  exact Real.smoothPulse.le_two_div hab t

theorem exists_uniform_smooth_interval_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b η : ℝ), 0 < η →
      ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
        (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ tsupport χ ⊆ Icc a b ∧
        (∀ t ∈ Icc (a + η) (b - η), χ t = 1) ∧
        ∀ t, |deriv χ t| ≤ C / η := by
  refine ⟨2, zero_lt_two, ?_⟩
  intro a b η hη
  have hl := lt_add_of_pos_right a hη
  have hr := sub_lt_self b hη
  refine ⟨_, Real.smoothWindow.contDiff a (a + η) (b - η) b,
    Real.smoothWindow.mem_Icc _ _ _ _, Real.smoothWindow.tsupport_subset hl hr,
    fun _ => Real.smoothWindow.eq_one hl hr, ?_⟩
  intro t
  simpa only [add_sub_cancel_left, sub_sub_cancel, max_self] using
    Real.smoothWindow.abs_deriv_le hl hr t

end DifferentialGeometry.Analysis
