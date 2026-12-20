/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.NormNum
public import ReasLib.Analysis.MetricSpace.Contraction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Derivative criteria for contractions on real intervals

A differentiable self-map of a closed interval is a strict contraction if
its within-interval derivative is continuous and has absolute value less
than one throughout the interval. A bound of one on the derivative on the
open interval, together with continuity at the endpoints, makes the map
nonexpanding. Conversely, a differentiable nonexpanding map has a
within-interval derivative of absolute value at most one, including at
the endpoints.
-/

@[expose] public section

/-- A differentiable self-map of a closed real interval whose derivative within the interval
is continuous and has absolute value strictly below one admits a positive Lipschitz constant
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
        simpa [Real.norm_eq_abs] using! hderiv_lt_one x hx)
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

/-- A self-map of a closed real interval that is continuous there and differentiable on
the open interval with `|deriv f x| ≤ 1` is nonexpanding on the closed interval.
The resulting bound also makes its restriction a nonexpanding subtype self-map. -/
theorem deriv_bound_one_on_interval_implies_nonexpanding
    {a b : ℝ} (f : ℝ → ℝ)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, |deriv f x| ≤ (1 : ℝ)) :
    (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ |x - y|) ∧
      IsContraction (Set.MapsTo.restrict f (Set.Icc a b) (Set.Icc a b) hmaps) := by
  have hdiffIcc : DifferentiableOn ℝ f (interior (Set.Icc a b)) := by
    simpa [interior_Icc] using hdiff
  have hderivBounds :
      ∀ x ∈ interior (Set.Icc a b), (-1 : ℝ) ≤ deriv f x ∧ deriv f x ≤ (1 : ℝ) := by
    intro x hx
    have hxIoo : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    have hderivx : |deriv f x| ≤ (1 : ℝ) := hderiv x hxIoo
    simpa using (abs_le.mp hderivx)
  have hsub_le :
      ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → f y - f x ≤ y - x := by
    intro x y hx hy hxy
    have hderivUpper : ∀ z ∈ interior (Set.Icc a b), deriv f z ≤ (1 : ℝ) := by
      intro z hz
      exact (hderivBounds z hz).2
    have hxy' :=
      Convex.image_sub_le_mul_sub_of_deriv_le (hD := convex_Icc a b)
        (f := f) (hf := hcont) (hf' := hdiffIcc) (C := 1) hderivUpper x hx y hy hxy
    simpa using hxy'
  have hneg_sub_le :
      ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → -(y - x) ≤ f y - f x := by
    intro x y hx hy hxy
    have hderivLower : ∀ z ∈ interior (Set.Icc a b), (-1 : ℝ) ≤ deriv f z := by
      intro z hz
      exact (hderivBounds z hz).1
    have hxy' :=
      Convex.mul_sub_le_image_sub_of_le_deriv (hD := convex_Icc a b)
        (f := f) (hf := hcont) (hf' := hdiffIcc) (C := -1) hderivLower x hx y hy hxy
    simpa using hxy'
  have habs_of_le :
      ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → |f x - f y| ≤ |x - y| := by
    intro x y hx hy hxy
    have hup : f y - f x ≤ y - x := hsub_le hx hy hxy
    have hlow : -(y - x) ≤ f y - f x := hneg_sub_le hx hy hxy
    have habs : |f y - f x| ≤ y - x := by
      exact (abs_le).2 ⟨hlow, hup⟩
    have hxy_nonpos : x - y ≤ 0 := sub_nonpos.mpr hxy
    have habs_xy : |x - y| = y - x := by
      calc
        |x - y| = -(x - y) := abs_of_nonpos hxy_nonpos
        _ = y - x := neg_sub x y
    calc
      |f x - f y| = |f y - f x| := by rw [abs_sub_comm]
      _ ≤ y - x := habs
      _ = |x - y| := habs_xy.symm
  have hnonexp :
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ |x - y| := by
    intro x hx y hy
    by_cases hxy : x ≤ y
    · exact habs_of_le hx hy hxy
    · have hyx : y ≤ x := le_of_not_ge hxy
      have hyxBound : |f y - f x| ≤ |y - x| := habs_of_le hy hx hyx
      simpa [abs_sub_comm] using hyxBound
  constructor
  · exact hnonexp
  · intro x y
    change |f (x : ℝ) - f (y : ℝ)| ≤ |(x : ℝ) - (y : ℝ)|
    exact hnonexp x x.property y y.property

/-- A differentiable function on a closed real interval that does not increase distances
has derivative within the interval of absolute value at most one at every point,
including the endpoints. -/
theorem contraction_on_interval_implies_deriv_bound_one
    {a b : ℝ} (f : ℝ → ℝ)
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    (hcontract : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ |x - y|) :
    ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| ≤ (1 : ℝ) := by
  intro x hx
  by_cases hablt : a < b
  · have hslope_abs_le_one :
        ∀ y ∈ Set.Icc a b, y ≠ x → |slope f x y| ≤ (1 : ℝ) := by
      intro y hy hyx
      have hcontract' : |f y - f x| ≤ |y - x| := by
        simpa [abs_sub_comm] using hcontract x hx y hy
      have hxypos : 0 < |y - x| := by
        exact abs_pos.mpr (sub_ne_zero.mpr hyx)
      rw [slope_def_field, abs_div]
      exact (div_le_iff₀ hxypos).2 (by simpa [one_mul] using hcontract')
    have hderivWithin :
        HasDerivWithinAt f (derivWithin f (Set.Icc a b) x) (Set.Icc a b) x :=
      (hdiff x hx).hasDerivWithinAt
    have htendsto :
        Filter.Tendsto (slope f x) (nhdsWithin x (Set.Icc a b \ {x}))
          (nhds (derivWithin f (Set.Icc a b) x)) :=
      (hasDerivWithinAt_iff_tendsto_slope).1 hderivWithin
    have hself : Set.Icc a b \ {x} ∈ nhdsWithin x (Set.Icc a b \ {x}) :=
      self_mem_nhdsWithin
    have hEventually :
        ∀ᶠ y in nhdsWithin x (Set.Icc a b \ {x}), slope f x y ∈ Set.Icc (-1 : ℝ) 1 := by
      filter_upwards [hself] with y hy
      have hyx : y ≠ x := by
        simpa [Set.mem_singleton_iff] using hy.2
      have habs : |slope f x y| ≤ (1 : ℝ) := hslope_abs_le_one y hy.1 hyx
      exact (abs_le.mp habs)
    have hNeBot : (nhdsWithin x (Set.Icc a b \ {x})).NeBot := by
      by_cases hxb : x < b
      · have hIocNeBot : (nhdsWithin x (Set.Ioc x b)).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT hxb]
          exact nhdsGT_neBot x
        have hsubset : Set.Ioc x b ⊆ Set.Icc a b \ {x} := by
          intro y hy
          refine ⟨?_, ?_⟩
          · refine ⟨?_, hy.2⟩
            exact le_trans hx.1 (le_of_lt hy.1)
          · have hyne : y ≠ x := ne_of_gt hy.1
            simp [Set.mem_singleton_iff, hyne]
        exact hIocNeBot.mono (nhdsWithin_mono x hsubset)
      · have hxb_ge : b ≤ x := le_of_not_gt hxb
        have hxb_eq : x = b := le_antisymm hx.2 hxb_ge
        have hax : a < x := by simpa [hxb_eq] using hablt
        have hIcoNeBot : (nhdsWithin x (Set.Ico a x)).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hax]
          exact nhdsLT_neBot x
        have hsubset : Set.Ico a x ⊆ Set.Icc a b \ {x} := by
          intro y hy
          refine ⟨?_, ?_⟩
          · refine ⟨hy.1, ?_⟩
            exact le_trans (le_of_lt hy.2) hx.2
          · simp [Set.mem_singleton_iff, hy.2.ne]
        exact hIcoNeBot.mono (nhdsWithin_mono x hsubset)
    have hmem : derivWithin f (Set.Icc a b) x ∈ Set.Icc (-1 : ℝ) 1 :=
      @IsClosed.mem_of_tendsto _ _ _ _ _ _ _ hNeBot isClosed_Icc htendsto hEventually
    exact (abs_le).2 hmem
  · have hba : b ≤ a := le_of_not_gt hablt
    have hEqba : b = a := le_antisymm hba (le_trans hx.1 hx.2)
    have hxeq : x = a := le_antisymm (le_trans hx.2 hba) hx.1
    subst x
    have hderivzero : derivWithin f (Set.Icc a b) a = 0 := by
      rw [hEqba]
      have hnotacc : ¬AccPt a (Filter.principal (Set.Icc a a)) := by
        rw [accPt_principal_iff_nhdsWithin]
        simp
      exact derivWithin_zero_of_not_accPt hnotacc
    rw [hderivzero]
    norm_num
