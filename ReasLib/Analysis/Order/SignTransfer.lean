/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-! Ordered transfer of signs on real intervals. -/

public section

open Set SignType

/-- A continuous real-valued function that does not vanish on a preconnected set has
the same sign at any two points of that set. -/
lemma IsPreconnected.sign_eq_of_continuousOn {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s)
    (hn : ∀ x ∈ s, f x ≠ 0) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    sign (f x) = sign (f y) := by
  have noOpposite {a b : X} (ha : a ∈ s) (hb : b ∈ s) (hfa : f a < 0) (hfb : 0 < f b) :
      False := by
    obtain ⟨z, hz, hfz⟩ := hs.intermediate_value ha hb hf ⟨hfa.le, hfb.le⟩
    exact hn z hz hfz
  rcases lt_or_gt_of_ne (hn x hx) with hfx | hfx <;>
    rcases lt_or_gt_of_ne (hn y hy) with hfy | hfy
  · rw [sign_neg hfx, sign_neg hfy]
  · exact (noOpposite hx hy hfx hfy).elim
  · exact (noOpposite hy hx hfy hfx).elim
  · rw [sign_pos hfx, sign_pos hfy]

/-- The increasing affine map between two nondegenerate
intervals sends interior points to interior points. -/
private lemma affineIntervalMap {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ MapsTo f (Ioo a b) (Ioo c d) := by
  -- A positive slope gives strict monotonicity, and the endpoints fix the range.
  let slope := (d - c) / (b - a)
  have hs : 0 < slope := div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)
  let f : ℝ → ℝ := fun x ↦ c + slope * (x - a)
  have hm : StrictMono f := fun _ _ h ↦
    add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h a) hs) c
  have ha : f a = c := by simp only [f, sub_self, mul_zero, add_zero]
  have hb : f b = d := by
    dsimp only [f, slope]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), add_sub_cancel]
  exact ⟨f, hm, fun _ hx ↦ ⟨ha ▸ hm hx.1, hb ▸ hm hx.2⟩⟩

/-- Equal signs at corresponding endpoints of open real
intervals allow a strictly increasing, sign-preserving map between the intervals. -/
private lemma intervalSignTransfer {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hl : sign a = sign c) (hr : sign b = sign d) :
    ∃ f : ℝ → ℝ, StrictMonoOn f (Ioo a b) ∧ MapsTo f (Ioo a b) (Ioo c d) ∧
      ∀ x ∈ Ioo a b, sign (f x) = sign x := by
  -- If zero lies outside the open interval, a single affine map preserves signs.
  by_cases hb : b ≤ 0
  · have hd : d ≤ 0 := le_of_not_gt fun hd ↦ hb.not_gt (sign_eq_one_iff.mp (hr.trans (sign_pos hd)))
    obtain ⟨f, hm, hmap⟩ := affineIntervalMap hab hcd
    exact ⟨f, hm.strictMonoOn _, hmap, fun x hx ↦
      (sign_neg ((hmap hx).2.trans_le hd)).trans (sign_neg (hx.2.trans_le hb)).symm⟩
  by_cases ha : 0 ≤ a
  · have hc : 0 ≤ c := le_of_not_gt fun hc ↦
      ha.not_gt (sign_eq_neg_one_iff.mp (hl.trans (sign_neg hc)))
    obtain ⟨f, hm, hmap⟩ := affineIntervalMap hab hcd
    exact ⟨f, hm.strictMonoOn _, hmap, fun x hx ↦
      (sign_pos (hc.trans_lt (hmap hx).1)).trans (sign_pos (ha.trans_lt hx.1)).symm⟩
  -- Otherwise interpolate on each side of zero, sending zero itself to zero.
  have ha' := lt_of_not_ge ha
  have hb' := lt_of_not_ge hb
  have hc := sign_eq_neg_one_iff.mp (hl.symm.trans (sign_neg ha'))
  have hd := sign_eq_one_iff.mp (hr.symm.trans (sign_pos hb'))
  obtain ⟨l, hlmono, hlmap⟩ := affineIntervalMap ha' hc
  obtain ⟨r, hrmono, hrmap⟩ := affineIntervalMap hb' hd
  let f : ℝ → ℝ := fun x ↦ if x < 0 then l x else if 0 < x then r x else 0
  have hneg (x : ℝ) (hx : x ∈ Ioo a b) (hn : x < 0) : f x ∈ Ioo c 0 := by
    simpa only [f, ite_eq_left hn] using hlmap (x := x) ⟨hx.1, hn⟩
  have hpos (x : ℝ) (hx : x ∈ Ioo a b) (hp : 0 < x) : f x ∈ Ioo 0 d := by
    simpa only [f, ite_eq_right hp.not_gt, ite_eq_left hp] using hrmap (x := x) ⟨hp, hx.2⟩
  have hz : f 0 = 0 := by simp only [f, lt_irrefl, ite_false]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases lt_trichotomy y 0 with hyn | rfl | hyp
    · simpa only [f, ite_eq_left hyn, ite_eq_left (hxy.trans hyn)] using hlmono hxy
    · rw [hz]
      exact (hneg x hx hxy).2
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · exact (hneg x hx hxn).2.trans (hpos y hy hyp).1
    · rw [hz]
      exact (hpos y hy hyp).1
    · simpa only [f, ite_eq_right hxp.not_gt, ite_eq_right hyp.not_gt, ite_eq_left hxp,
        ite_eq_left hyp] using hrmono hxy
  · intro x hx
    rcases lt_trichotomy x 0 with hn | rfl | hp
    · exact ⟨(hneg x hx hn).1, (hneg x hx hn).2.trans hd⟩
    · rw [hz]
      exact ⟨hc, hd⟩
    · exact ⟨hc.trans (hpos x hx hp).1, (hpos x hx hp).2⟩
  · intro x hx
    rcases lt_trichotomy x 0 with hn | rfl | hp
    · rw [sign_neg (hneg x hx hn).2, sign_neg hn]
    · rw [hz]
    · rw [sign_pos (hpos x hx hp).1, sign_pos hp]

/-- Two increasing continuous functions with matching
endpoint signs allow ordered sign transfer on their open gaps. -/
private lemma increasingGapSignTransfer {f g : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc c d))
    (hmf : StrictMonoOn f (Icc a b)) (hmg : StrictMonoOn g (Icc c d))
    (hl : sign (f a) = sign (g c)) (hr : sign (f b) = sign (g d)) :
    ∃ k : ℝ → ℝ, StrictMonoOn k (Ioo a b) ∧ MapsTo k (Ioo a b) (Ioo c d) ∧
      ∀ x ∈ Ioo a b, sign (g (k x)) = sign (f x) := by
  -- Match values first and then lift to the inputs using the interval image theorem.
  classical
  obtain ⟨j, hj, hjmap, hjs⟩ := intervalSignTransfer
    (hmf ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab) (hmg ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩ hcd) hl hr
  have hfmap : MapsTo f (Ioo a b) (Ioo (f a) (f b)) := by
    intro x hx
    rw [← hf.image_Ioo_of_strictMonoOn hab.le hmf]
    exact mem_image_of_mem f hx
  have he (x : ℝ) (hx : x ∈ Ioo a b) : ∃ y ∈ Ioo c d, g y = j (f x) := by
    have hm := hjmap (hfmap hx)
    rwa [← hg.image_Ioo_of_strictMonoOn hcd.le hmg] at hm
  let k (x : ℝ) := if hx : x ∈ Ioo a b then (he x hx).choose else 0
  have hk (x : ℝ) (hx : x ∈ Ioo a b) : k x ∈ Ioo c d ∧ g (k x) = j (f x) := by
    simpa only [k, dite_eq_left hx] using (he x hx).choose_spec
  refine ⟨k, ?_, fun x hx ↦ (hk x hx).1, fun x hx ↦ ?_⟩
  · intro x hx y hy hxy
    -- A strict inequality of the matched values gives the corresponding input order.
    have hv := hj (hfmap hx) (hfmap hy) (hmf (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)
    rw [← (hk x hx).2, ← (hk y hy).2] at hv
    exact (hmg.lt_iff_lt (Ioo_subset_Icc_self (hk x hx).1) (Ioo_subset_Icc_self (hk y hy).1)).mp hv
  · rw [(hk x hx).2, hjs _ (hfmap hx)]

/-- Continuous real functions with the same strict monotonicity direction and matching
endpoint signs admit a strictly increasing reparametrization between the open intervals
that matches the signs of the two functions. -/
lemma Function.existsStrictMonoOnSignTransferOnIoo {f g : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc c d))
    (hdir : (StrictMonoOn f (Icc a b) ∧ StrictMonoOn g (Icc c d)) ∨
      (StrictAntiOn f (Icc a b) ∧ StrictAntiOn g (Icc c d)))
    (hl : sign (f a) = sign (g c)) (hr : sign (f b) = sign (g d)) :
    ∃ k : ℝ → ℝ, StrictMonoOn k (Ioo a b) ∧ MapsTo k (Ioo a b) (Ioo c d) ∧
      ∀ x ∈ Ioo a b, sign (g (k x)) = sign (f x) := by
  -- Negate both functions in the decreasing case, preserving the endpoint agreements.
  rcases hdir with ⟨hmf, hmg⟩ | ⟨hmf, hmg⟩
  · exact increasingGapSignTransfer hab hcd hf hg hmf hmg hl hr
  · have hsign (u v : ℝ) (h : sign u = sign v) : sign (-u) = sign (-v) := by
      rw [Left.sign_neg, Left.sign_neg, h]
    obtain ⟨k, hk, hmap, hs⟩ := increasingGapSignTransfer hab hcd hf.neg hg.neg
      (fun _ hx _ hy hxy ↦ neg_lt_neg (hmf hx hy hxy))
      (fun _ hx _ hy hxy ↦ neg_lt_neg (hmg hx hy hxy)) (hsign _ _ hl) (hsign _ _ hr)
    refine ⟨k, hk, hmap, fun x hx ↦ ?_⟩
    simpa only [Pi.neg_apply, Left.sign_neg, neg_inj] using hs x hx
