/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Tactic
public section
noncomputable section
open Filter Topology

/-- Relative error with respect to the approximant's norm forces convergence,
provided the approximants are eventually nonzero. -/
theorem tendsto_of_norm_sub_div_norm_tendsto_zero
    {α E : Type*} [NormedAddCommGroup E] {l : Filter α} {u : α → E} {v : E}
    (hne : ∀ᶠ a in l, u a ≠ 0)
    (h : Tendsto (fun a => ‖u a-v‖/‖u a‖) l (𝓝 0)) :
    Tendsto u l (𝓝 v) := by
  have hsmall : ∀ᶠ a in l, ‖u a-v‖/‖u a‖ ≤ (1:ℝ)/2 :=
    h.eventually_le_const (by norm_num)
  have hbound : ∀ᶠ a in l, ‖u a-v‖ ≤ (2*‖v‖)*(‖u a-v‖/‖u a‖) := by
    filter_upwards [hne,hsmall] with a ha hs
    have hp : 0 < ‖u a‖ := norm_pos_iff.mpr ha
    have herr : 0 ≤ ‖u a-v‖/‖u a‖ := div_nonneg (norm_nonneg _) hp.le
    have htri : ‖u a‖ ≤ ‖v‖+‖u a-v‖ := by
      calc
        ‖u a‖ = ‖v+(u a-v)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have he : (‖u a-v‖/‖u a‖)*‖u a‖ = ‖u a-v‖ := div_mul_cancel₀ _ hp.ne'
    have hn : ‖u a‖ ≤ 2*‖v‖ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hn herr]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun a => norm_nonneg _)) hbound
  simpa using h.const_mul (2*‖v‖)

/-- Relative error measured after an inverse-Lipschitz map still forces convergence.
No differentiability, completeness or finite-dimensional assumption is needed. -/
theorem AntilipschitzWith.tendsto_of_dist_div_norm_tendsto_zero
    {α E F : Type*} [NormedAddCommGroup E] [PseudoMetricSpace F]
    {l : Filter α} {u : α → E} {v : E} {f : E → F} {C : NNReal}
    (hf : AntilipschitzWith C f) (hne : ∀ᶠ a in l, u a ≠ 0)
    (h : Tendsto (fun a => dist (f (u a)) (f v)/‖u a‖) l (𝓝 0)) :
    Tendsto u l (𝓝 v) := by
  apply tendsto_of_norm_sub_div_norm_tendsto_zero hne
  apply squeeze_zero (fun a => div_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun a => ?_)
    (by simpa using h.const_mul (C:ℝ))
  calc
    ‖u a-v‖/‖u a‖ ≤ ((C:ℝ)*dist (f (u a)) (f v))/‖u a‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      simpa only [dist_eq_norm] using hf.le_mul_dist (u a) v
    _ = (C:ℝ)*(dist (f (u a)) (f v)/‖u a‖) := by ring
