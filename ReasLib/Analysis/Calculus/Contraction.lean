/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.NormNum

@[expose] public section

/-- A differentiable self-map of a closed real interval whose derivative within the interval
is continuous and has absolute value strictly below one has a positive Lipschitz constant
strictly below one on the interval. -/
theorem deriv_strict_bound_on_interval_implies_strict_contraction
    {a b : ℝ} (f : ℝ → ℝ)
    (_hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    (hcontDeriv : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b))
    (hderiv_lt_one : ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| < (1 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ c * |x - y| := by
  obtain ⟨c0, hc0_lt_one, hbound0⟩ :
      ∃ c0 : ℝ, c0 < 1 ∧
        ∀ x ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ ≤ c0 :=
    isCompact_Icc.exists_forall_le' (α := OrderDual ℝ)
      (f := fun x => ‖derivWithin f (Set.Icc a b) x‖)
      hcontDeriv.norm (a := (1 : ℝ)) (by
        intro x hx
        simpa [Real.norm_eq_abs] using hderiv_lt_one x hx)
  have hc_pos : 0 < max c0 ((1 : ℝ) / 2) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
      (le_max_right c0 ((1 : ℝ) / 2))
  have hc_lt_one : max c0 ((1 : ℝ) / 2) < 1 :=
    max_lt hc0_lt_one (by norm_num : ((1 : ℝ) / 2) < 1)
  have hbound : ∀ x ∈ Set.Icc a b,
      ‖derivWithin f (Set.Icc a b) x‖ ≤ max c0 ((1 : ℝ) / 2) := by
    intro x hx
    exact le_trans (hbound0 x hx) (le_max_left c0 ((1 : ℝ) / 2))
  refine ⟨max c0 ((1 : ℝ) / 2), hc_pos, hc_lt_one, ?_⟩
  intro x hx y hy
  have hnorm : ‖f x - f y‖ ≤ max c0 ((1 : ℝ) / 2) * ‖x - y‖ := by
    simpa using
      (Convex.norm_image_sub_le_of_norm_derivWithin_le
        (f := f) (s := Set.Icc a b) (x := y) (y := x)
        hdiff hbound (convex_Icc a b) hy hx)
  simpa [Real.norm_eq_abs] using hnorm
