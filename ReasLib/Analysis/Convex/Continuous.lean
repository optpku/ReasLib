/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Order.Bornology
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.Set
public import ReasLib.Topology.Semicontinuity.EReal

@[expose] public section

open scoped Topology

/-- At a left endpoint of its effective domain, a lower semicontinuous convex
extended-real-valued function avoiding bottom on that domain has a continuous real-valued
restriction. -/
private lemma continuousWithinAt_toReal_of_leftEndpoint
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ} (ha : a ∈ effective_domain f)
    (hleft : ∀ y ∈ effective_domain f, a ≤ y) :
    ContinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  let s : Set ℝ := effective_domain f
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  have hg_lsc : LowerSemicontinuousWithinAt g s a :=
    lowerSemicontinuousWithinAt_toReal_effectiveDomain h_closed h_ne_bot ha
  refine (continuousWithinAt_iff_lower_upperSemicontinuousWithinAt).2 ⟨hg_lsc, ?_⟩
  by_cases hsingle : ∀ y ∈ s, y = a
  · have hs_eq : s = ({a} : Set ℝ) := by
      ext y
      constructor
      · intro hy
        exact Set.mem_singleton_iff.mpr (hsingle y hy)
      · intro hy
        simpa [Set.mem_singleton_iff.mp hy] using ha
    -- On a singleton effective domain, continuity is immediate.
    simpa [s, g, hs_eq] using
      (continuousWithinAt_singleton :
        ContinuousWithinAt g ({a} : Set ℝ) a).upperSemicontinuousWithinAt
  · have hnontrivial : ∃ c ∈ s, c ≠ a := by
      by_contra hnontrivial
      apply hsingle
      intro y hy
      by_contra hya
      exact hnontrivial ⟨y, hy, hya⟩
    rcases hnontrivial with ⟨c, hc, hca⟩
    have hac : a < c := lt_of_le_of_ne (hleft c hc) (Ne.symm hca)
    have hca_pos : 0 < c - a := sub_pos.mpr hac
    have hconv : ConvexOn ℝ s g := convexOn_toReal_of_is_convex_function h_convex h_ne_bot
    let φ : ℝ → ℝ := fun x ↦
      (1 - (x - a) / (c - a)) * g a + ((x - a) / (c - a)) * g c
    have hφ_cont : ContinuousWithinAt φ s a := by
      -- The affine comparison function is continuous everywhere.
      exact (by fun_prop : ContinuousAt φ a).continuousWithinAt
    have hφ_upper : UpperSemicontinuousWithinAt φ s a :=
      hφ_cont.upperSemicontinuousWithinAt
    rw [upperSemicontinuousWithinAt_iff]
    intro y hy
    have hφa : φ a < y := by
      simpa [φ, g, hca_pos.ne'] using hy
    have hφ_event :
        ∀ᶠ x in 𝓝[s] a, φ x < y :=
      (upperSemicontinuousWithinAt_iff.mp hφ_upper) y hφa
    have hltc : ∀ᶠ x in 𝓝[s] a, x ∈ s ∧ x < c := by
      simpa [s] using (inter_mem_nhdsWithin s (Iio_mem_nhds hac))
    filter_upwards [hltc, hφ_event] with x hx hφx
    have hx_left : a ≤ x := hleft x hx.1
    have hxIcc : x ∈ Set.Icc a c := ⟨hx_left, hx.2.le⟩
    let t : ℝ := (x - a) / (c - a)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr hx_left) hca_pos.le
      · have hnum_le : x - a ≤ c - a := by linarith
        have ht_le : (x - a) / (c - a) ≤ (c - a) / (c - a) :=
          div_le_div_of_nonneg_right hnum_le hca_pos.le
        simpa [hca_pos.ne'] using ht_le
    have hsum : (1 - t) + t = 1 := by ring
    have hxeq : (1 - t) * a + t * c = x := by
      dsimp [t]
      field_simp [hca_pos.ne']
      ring
    have hconv_bound :
        g x ≤ (1 - t) * g a + t * g c := by
      -- Convexity bounds the function by the chord through `(a, g a)` and `(c, g c)`.
      simpa [g, hxeq, t, smul_eq_mul] using
        hconv.2 ha hc (sub_nonneg.mpr ht.2) ht.1 hsum
    exact lt_of_le_of_lt (by simpa [φ, g, t] using hconv_bound) hφx

/-- At a right endpoint of its effective domain, a lower semicontinuous convex
extended-real-valued function avoiding bottom on that domain has a continuous real-valued
restriction. -/
private lemma continuousWithinAt_toReal_of_rightEndpoint
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ} (ha : a ∈ effective_domain f)
    (hright : ∀ y ∈ effective_domain f, y ≤ a) :
    ContinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  let s : Set ℝ := effective_domain f
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  have hg_lsc : LowerSemicontinuousWithinAt g s a :=
    lowerSemicontinuousWithinAt_toReal_effectiveDomain h_closed h_ne_bot ha
  refine (continuousWithinAt_iff_lower_upperSemicontinuousWithinAt).2 ⟨hg_lsc, ?_⟩
  by_cases hsingle : ∀ y ∈ s, y = a
  · have hs_eq : s = ({a} : Set ℝ) := by
      ext y
      constructor
      · intro hy
        exact Set.mem_singleton_iff.mpr (hsingle y hy)
      · intro hy
        simpa [Set.mem_singleton_iff.mp hy] using ha
    -- On a singleton effective domain, continuity is immediate.
    simpa [s, g, hs_eq] using
      (continuousWithinAt_singleton :
        ContinuousWithinAt g ({a} : Set ℝ) a).upperSemicontinuousWithinAt
  · have hnontrivial : ∃ c ∈ s, c ≠ a := by
      by_contra hnontrivial
      apply hsingle
      intro y hy
      by_contra hya
      exact hnontrivial ⟨y, hy, hya⟩
    rcases hnontrivial with ⟨c, hc, hca⟩
    have hca : c < a := lt_of_le_of_ne (hright c hc) hca
    have hac_pos : 0 < a - c := sub_pos.mpr hca
    have hconv : ConvexOn ℝ s g := convexOn_toReal_of_is_convex_function h_convex h_ne_bot
    let φ : ℝ → ℝ := fun x ↦
      (1 - (a - x) / (a - c)) * g a + ((a - x) / (a - c)) * g c
    have hφ_cont : ContinuousWithinAt φ s a := by
      -- The affine comparison function is continuous everywhere.
      exact (by fun_prop : ContinuousAt φ a).continuousWithinAt
    have hφ_upper : UpperSemicontinuousWithinAt φ s a :=
      hφ_cont.upperSemicontinuousWithinAt
    rw [upperSemicontinuousWithinAt_iff]
    intro y hy
    have hφa : φ a < y := by
      simpa [φ, g, hac_pos.ne'] using hy
    have hφ_event :
        ∀ᶠ x in 𝓝[s] a, φ x < y :=
      (upperSemicontinuousWithinAt_iff.mp hφ_upper) y hφa
    have hgtc : ∀ᶠ x in 𝓝[s] a, x ∈ s ∧ c < x := by
      simpa [s] using (inter_mem_nhdsWithin s (Ioi_mem_nhds hca))
    filter_upwards [hgtc, hφ_event] with x hx hφx
    have hx_right : x ≤ a := hright x hx.1
    have hxIcc : x ∈ Set.Icc c a := ⟨hx.2.le, hx_right⟩
    let t : ℝ := (a - x) / (a - c)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr hx_right) hac_pos.le
      · have hnum_le : a - x ≤ a - c := by linarith
        have ht_le : (a - x) / (a - c) ≤ (a - c) / (a - c) :=
          div_le_div_of_nonneg_right hnum_le hac_pos.le
        simpa [hac_pos.ne'] using ht_le
    have hsum : (1 - t) + t = 1 := by ring
    have hxeq : (1 - t) * a + t * c = x := by
      dsimp [t]
      field_simp [hac_pos.ne']
      ring
    have hconv_bound :
        g x ≤ (1 - t) * g a + t * g c := by
      -- Convexity again bounds the function by the chord
      -- through the endpoint and an interior point.
      simpa [g, hxeq, t, smul_eq_mul] using
        hconv.2 ha hc (sub_nonneg.mpr ht.2) ht.1 hsum
    exact lt_of_le_of_lt (by simpa [φ, g, t] using hconv_bound) hφx

/-- The real-valued restriction of a lower semicontinuous convex extended-real-valued
function on `ℝ` is continuous on its effective domain if the function avoids bottom there. -/
theorem continuousOn_toReal_effective_domain
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) := by
  let s : Set ℝ := effective_domain f
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  have hs_convex : Convex ℝ s := effective_domain_convex_of_is_convex_function h_convex
  have hg_convex : ConvexOn ℝ s g := convexOn_toReal_of_is_convex_function h_convex h_ne_bot
  intro x hx
  by_cases hx_int : x ∈ interior s
  · -- Interior points are handled by mathlib's continuity theorem for real-valued convex functions.
    have hcont_int : ContinuousWithinAt g (interior s) x := hg_convex.continuousOn_interior x hx_int
    have hcont_at : ContinuousAt g x :=
      (continuousWithinAt_iff_continuousAt (isOpen_interior.mem_nhds hx_int)).1 hcont_int
    exact hcont_at.continuousWithinAt
  · -- A non-interior point of a convex subset of `ℝ` is a left or right endpoint.
    rcases endpointOrder_of_mem_convex_not_mem_interior hs_convex hx hx_int with hleft | hright
    · exact continuousWithinAt_toReal_of_leftEndpoint h_closed h_convex h_ne_bot hx hleft
    · exact continuousWithinAt_toReal_of_rightEndpoint h_closed h_convex h_ne_bot hx hright

/-- A proper lower semicontinuous convex extended-real-valued function on `ℝ` is
continuous on its effective domain. -/
theorem continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate
    {f : ℝ → EReal} (hproper : IsProperExtendedRealFunction f) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) :
    ContinuousOn f (effective_domain f) := by
  have hcore : ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) :=
    continuousOn_toReal_effective_domain h_closed h_convex (fun x _ ↦ hproper.ne_bot x)
  intro x hx
  have hcoe :
      ContinuousWithinAt (fun z ↦ (((f z).toReal : ℝ) : EReal)) (effective_domain f) x :=
    continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt (hcore x hx)
  -- On the effective domain, `f` agrees with its finite-valued coercion back to `EReal`.
  refine hcoe.congr ?_ ?_
  · intro z hz
    exact (EReal.coe_toReal (mem_effective_domain.mp hz).ne (hproper.ne_bot z)).symm
  · exact (EReal.coe_toReal (mem_effective_domain.mp hx).ne (hproper.ne_bot x)).symm

/-- The real-valued restriction of a proper lower semicontinuous convex
extended-real-valued function on `ℝ` is continuous on its effective domain. -/
theorem continuousOn_toReal_effective_domain_of_proper
    {f : ℝ → EReal} [IsProperExtendedRealFunction f] (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) :
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) := by
  -- Properness globally rules out `⊥`, so the generic `toReal` bridge applies directly.
  exact continuousOn_toReal_effective_domain
    h_closed h_convex (fun x _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) x)

/- The whole-ball boundedness argument is adapted from Optlib by Zichen Wang (2024),
released under Apache-2.0; the frozen original source and recovery mapping are recorded
in experiment/optlib-merge. -/
open Set Metric Bornology in
/-- An upper bounded convex real function on a ball is bounded on the whole ball.
No positivity of the radius, separation, completeness or finite dimension is required. -/
theorem ConvexOn.isBounded_image_ball_of_bddAbove {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} {r : ℝ}
    (hf : ConvexOn ℝ (ball x r) f) (hupper : BddAbove (f '' ball x r)) :
    IsBounded (f '' ball x r) := by
  apply hupper.isBounded
  obtain ⟨M,hM⟩ := hupper
  refine ⟨2*f x-M,?_⟩
  rintro z ⟨y,hy,rfl⟩
  have hreflect : (2 : ℝ) • x-y ∈ ball x r := by
    have heq : (2 : ℝ) • x-y-x = -(y-x) := by rw [two_smul]; abel
    simpa only [mem_ball,dist_eq_norm,heq,norm_neg] using hy
  have hcenter : (1/2 : ℝ) • y+(1/2 : ℝ) • ((2 : ℝ) • x-y) = x := by
    calc
      _ = ((1/2 : ℝ)*2) • x := by rw [smul_sub,smul_smul]; abel
      _ = x := by norm_num
  have hmid := hf.2 hy hreflect (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  rw [hcenter] at hmid
  simp only [smul_eq_mul] at hmid
  have hu := hM (mem_image_of_mem f hreflect)
  linarith
