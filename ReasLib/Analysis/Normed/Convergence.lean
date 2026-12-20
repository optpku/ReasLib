/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Analysis.Real.Sqrt
import ReasLib.Analysis.Series.Dissipation
import Mathlib.Tactic

/-!
# Convergence from relative error and squared norm bounds

If approximants are eventually nonzero and the error divided by the
approximant norm tends to zero, the approximants converge to the target.
The same conclusion holds when the numerator is the distance between the
images under an antilipschitz map.

A sequence also tends to zero if its squared norms tend to zero, or if
a scalar sequence tending to zero bounds a fixed positive multiple of
those squared norms.
-/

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

/-- A vector whose norm square tends to zero tends to zero. -/
public theorem ADMM.ConvergenceProof.tendsto_zero_of_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} (h : Tendsto (fun k ↦ ‖x k‖ ^ 2) atTop (nhds 0)) :
    Tendsto x atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

/-- If a storage sequence tends to zero and dominates a fixed positive multiple of
the squared norm, the underlying vector sequence tends to zero. -/
public theorem Real.tendsto_zero_of_mul_norm_sq_le_storage {E : Type*} [SeminormedAddCommGroup E]
    {U : ℕ → ℝ} {x : ℕ → E} {ζ : ℝ} (hζ : 0 < ζ)
    (hlower : ∀ k, ζ * ‖x k‖ ^ 2 ≤ U k)
    (hU : Tendsto U atTop (nhds 0)) : Tendsto x atTop (nhds 0) := by
  apply ADMM.ConvergenceProof.tendsto_zero_of_norm_sq
  exact ADMM.ConvergenceProof.storage_coercive_tendsto_zero hζ (fun k ↦ sq_nonneg _) hlower hU
