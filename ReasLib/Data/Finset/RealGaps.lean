/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-! Positive lower bounds, gaps and increasing maps for finite families of reals. -/

public section

open Set

/-- A finite family of positive reals has a positive lower bound, even for an empty index type. -/
theorem Real.exists_pos_forall_le_of_finite {ι : Type*} [Finite ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ δ, 0 < δ ∧ ∀ i, δ ≤ d i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min d
    exact ⟨d i₀, hd i₀, hi₀⟩

/-- A non-anchor point strictly between two anchors lies in an open interval with
anchor endpoints and no interior anchors. -/
private lemma Finset.existsConsecutiveAnchors {A : Finset ℝ} {l u x : ℝ}
    (hl : l ∈ A) (hu : u ∈ A) (hx : x ∈ Set.Ioo l u) (hnot : x ∉ A) :
    ∃ a ∈ A, ∃ b ∈ A, x ∈ Set.Ioo a b ∧ Disjoint (A : Set ℝ) (Set.Ioo a b) := by
  classical
  -- Take the closest anchor strictly below and strictly above the point.
  let left := A.filter (· < x)
  let right := A.filter (x < ·)
  have hleft : left.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨hl, hx.1⟩⟩
  have hright : right.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, hx.2⟩⟩
  have ha := Finset.mem_filter.mp (left.max'_mem hleft)
  have hb := Finset.mem_filter.mp (right.min'_mem hright)
  refine ⟨_, ha.1, _, hb.1, ⟨ha.2, hb.2⟩, Set.disjoint_left.mpr ?_⟩
  intro z hz hgap
  rcases lt_trichotomy z x with hzx | rfl | hxz
  · exact hgap.1.not_ge (left.le_max' z (Finset.mem_filter.mpr ⟨hz, hzx⟩))
  · exact hnot hz
  · exact hgap.2.not_ge (right.min'_le z (Finset.mem_filter.mpr ⟨hz, hxz⟩))

/-- Ordered points in anchor-free gaps either belong
to the very same gap, or the second gap starts at or after the first ends. -/
private lemma consecutiveGapsOrdered {A : Set ℝ} {a b c d x y : ℝ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hgap : Disjoint A (Ioo a b)) (hgap' : Disjoint A (Ioo c d))
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo c d) (hxy : x < y) :
    (a = c ∧ b = d) ∨ b ≤ c := by
  -- An anchor cannot lie strictly inside either of the two gaps.
  by_cases hbc : b ≤ c
  · exact Or.inr hbc
  have hac : a = c := le_antisymm
    (le_of_not_gt fun hca ↦ disjoint_left.mp hgap' ha ⟨hca, hx.1.trans (hxy.trans hy.2)⟩)
    (le_of_not_gt fun hac ↦ disjoint_left.mp hgap hc ⟨hac, lt_of_not_ge hbc⟩)
  subst c
  exact Or.inl ⟨rfl, le_antisymm
    (le_of_not_gt fun hdb ↦ disjoint_left.mp hgap hd ⟨hy.1.trans hy.2, hdb⟩)
    (le_of_not_gt fun hbd ↦ disjoint_left.mp hgap' hb ⟨hx.1.trans hx.2, hbd⟩)⟩

/-- Strictly increasing maps on the occupied gaps of a finite anchor set give a strictly
increasing map on the bounded sample, when the gap maps land between the ordered anchor images. If the anchor map and gap maps
satisfy a relation on their respective sample points, so does the resulting map on the sample. -/
lemma Finset.existsStrictMonoOnOfGapMaps {A S : Finset ℝ} {l u : ℝ}
    (hl : l ∈ A) (hu : u ∈ A) (hS : (S : Set ℝ) ⊆ Set.Ioo l u) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (A : Set ℝ)) {P : ℝ → ℝ → Prop}
    (hAnchor : ∀ x ∈ S, x ∈ A → P x (f x))
    (hGap : ∀ a ∈ A, ∀ b ∈ A, Disjoint (A : Set ℝ) (Set.Ioo a b) →
      (↑S ∩ Set.Ioo a b : Set ℝ).Nonempty →
      ∃ k : ℝ → ℝ, StrictMonoOn k (Set.Ioo a b) ∧
      MapsTo k (Set.Ioo a b) (Set.Ioo (f a) (f b)) ∧
        ∀ x ∈ S, x ∈ Set.Ioo a b → P x (k x)) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (S : Set ℝ) ∧ ∀ x ∈ S, P x (g x) := by
  classical
  -- Choose once per endpoint pair, so sample points in the same gap use the same map.
  let admissible (a b : ℝ) := a ∈ A ∧ b ∈ A ∧ Disjoint (A : Set ℝ) (Set.Ioo a b) ∧
    (↑S ∩ Set.Ioo a b : Set ℝ).Nonempty
  have hMaps (a b : ℝ) (h : admissible a b) := hGap a h.1 b h.2.1 h.2.2.1 h.2.2.2
  let resample (a b : ℝ) : ℝ → ℝ := if h : admissible a b then (hMaps a b h).choose else id
  have hMapsSpec {a b : ℝ} (h : admissible a b) :
      StrictMonoOn (resample a b) (Set.Ioo a b) ∧
      MapsTo (resample a b) (Set.Ioo a b) (Set.Ioo (f a) (f b)) ∧
      ∀ x ∈ S, x ∈ Set.Ioo a b → P x (resample a b x) := by
    simpa only [resample, dite_eq_left h] using (hMaps a b h).choose_spec
  have hEndpoints (x : ℝ) (hx : x ∈ S ∧ x ∉ A) :
      ∃ ab : ℝ × ℝ, admissible ab.1 ab.2 ∧ x ∈ Set.Ioo ab.1 ab.2 := by
    obtain ⟨a, ha, b, hb, hxab, hab⟩ := A.existsConsecutiveAnchors hl hu (hS hx.1) hx.2
    exact ⟨(a, b), ⟨ha, hb, hab, ⟨x, hx.1, hxab⟩⟩, hxab⟩
  let g (x : ℝ) := if hx : x ∈ S ∧ x ∉ A then
    resample (hEndpoints x hx).choose.1 (hEndpoints x hx).choose.2 x else f x
  have hOnAnchor (x : ℝ) (hx : x ∈ A) : g x = f x := by
    simp only [g, dite_eq_right (fun h : x ∈ S ∧ x ∉ A ↦ h.2 hx)]
  have hInGap (x : ℝ) (hx : x ∈ S) (hn : x ∉ A) :
      ∃ a b, admissible a b ∧ x ∈ Set.Ioo a b ∧ g x = resample a b x := by
    obtain ⟨hab, hxab⟩ := (hEndpoints x ⟨hx, hn⟩).choose_spec
    refine ⟨_, _, hab, hxab, ?_⟩
    simp only [g, dite_eq_left (And.intro hx hn)]
  refine ⟨g, ?_, ?_⟩
  · intro x hx y hy hxy
    -- Within a gap use its map; across gaps use the intervening anchor values.
    by_cases hxa : x ∈ A
    · rw [hOnAnchor x hxa]
      by_cases hya : y ∈ A
      · rw [hOnAnchor y hya]
        exact hf hxa hya hxy
      obtain ⟨c, d, hcd, hyd, rflEq⟩ := hInGap y hy hya
      rw [rflEq]
      have hxc : x ≤ c := le_of_not_gt fun hcx ↦
        Set.disjoint_left.mp hcd.2.2.1 hxa ⟨hcx, hxy.trans hyd.2⟩
      exact (hf.monotoneOn hxa hcd.1 hxc).trans_lt ((hMapsSpec hcd).2.1 hyd).1
    obtain ⟨a, b, hab, hxb, hgx⟩ := hInGap x hx hxa
    rw [hgx]
    have hgb := ((hMapsSpec hab).2.1 hxb).2
    by_cases hya : y ∈ A
    · rw [hOnAnchor y hya]
      have hby : b ≤ y := le_of_not_gt fun hyb ↦
        Set.disjoint_left.mp hab.2.2.1 hya ⟨hxb.1.trans hxy, hyb⟩
      exact hgb.trans_le (hf.monotoneOn hab.2.1 hya hby)
    obtain ⟨c, d, hcd, hyd, hgy⟩ := hInGap y hy hya
    rw [hgy]
    rcases consecutiveGapsOrdered hab.1 hab.2.1 hcd.1 hcd.2.1 hab.2.2.1 hcd.2.2.1
        hxb hyd hxy with ⟨rfl, rfl⟩ | hbc
    · exact (hMapsSpec hab).1 hxb hyd hxy
    · exact lt_trans hgb
        (lt_of_le_of_lt (hf.monotoneOn hab.2.1 hcd.1 hbc) ((hMapsSpec hcd).2.1 hyd).1)
  · intro x hx
    by_cases ha : x ∈ A
    · rw [hOnAnchor x ha]
      exact hAnchor x hx ha
    obtain ⟨a, b, hab, hxab, hgx⟩ := hInGap x hx ha
    rw [hgx]
    exact (hMapsSpec hab).2.2 x hx hxab

/-- For a point outside a finite real anchor set, there is a representative in its gap
chosen from zero, unit offsets from anchors, or midpoints of pairs of anchors. The closed
unoriented interval from the point to the representative contains no anchor. -/
lemma Finset.existsSampleInAnchorGap (A : Finset ℝ) {x : ℝ} (hx : x ∉ A) :
    ∃ t : ℝ, (t = 0 ∨ ∃ a ∈ A, t = a - 1 ∨ t = a + 1 ∨ ∃ b ∈ A, t = (a + b) / 2) ∧
      ∀ z ∈ Set.uIcc x t, z ∉ A := by
  classical
  let L := A.filter (· < x)
  let U := A.filter (x < ·)
  -- A gap is determined by the two neighboring anchors, when they exist.
  by_cases hL : L.Nonempty
  · let a := L.max' hL
    have ha := Finset.mem_filter.mp (L.max'_mem hL)
    have hlower (z : ℝ) (hz : z ∈ A) (hzx : z < x) : z ≤ a :=
      L.le_max' z (Finset.mem_filter.mpr ⟨hz, hzx⟩)
    by_cases hU : U.Nonempty
    · let b := U.min' hU
      have hb := Finset.mem_filter.mp (U.min'_mem hU)
      have hab : a < b := ha.2.trans hb.2
      refine ⟨(a + b) / 2, Or.inr ⟨a, ha.1, Or.inr (Or.inr ⟨b, hb.1, rfl⟩)⟩, ?_⟩
      have ht : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      intro z hz hzA
      have hz' : z ∈ Set.Ioo a b := ordConnected_Ioo.uIcc_subset ⟨ha.2, hb.2⟩ ht hz
      rcases lt_trichotomy z x with hn | rfl | hp
      · exact hz'.1.not_ge (hlower z hzA hn)
      · exact hx hzA
      · exact hz'.2.not_ge (U.min'_le z (Finset.mem_filter.mpr ⟨hzA, hp⟩))
    · -- With no upper anchor, a point one unit above the last anchor suffices.
      refine ⟨a + 1, Or.inr ⟨a, ha.1, Or.inr (Or.inl rfl)⟩, ?_⟩
      have ht : a < a + 1 := lt_add_of_pos_right _ zero_lt_one
      intro z hz hzA
      have haz : a < z := ordConnected_Ioi.uIcc_subset ha.2 ht hz
      rcases lt_trichotomy z x with hn | rfl | hp
      · exact haz.not_ge (hlower z hzA hn)
      · exact hx hzA
      · exact hU ⟨z, Finset.mem_filter.mpr ⟨hzA, hp⟩⟩
  · by_cases hU : U.Nonempty
    · -- With no lower anchor, use the point one unit below the first anchor.
      let b := U.min' hU
      have hb := Finset.mem_filter.mp (U.min'_mem hU)
      refine ⟨b - 1, Or.inr ⟨b, hb.1, Or.inl rfl⟩, ?_⟩
      have ht : b - 1 < b := sub_lt_self _ zero_lt_one
      intro z hz hzA
      have hzb : z < b := ordConnected_Iio.uIcc_subset hb.2 ht hz
      rcases lt_trichotomy z x with hn | rfl | hp
      · exact hL ⟨z, Finset.mem_filter.mpr ⟨hzA, hn⟩⟩
      · exact hx hzA
      · exact hzb.not_ge (U.min'_le z (Finset.mem_filter.mpr ⟨hzA, hp⟩))
    · -- An empty anchor set has only one gap, sampled by zero.
      refine ⟨0, Or.inl rfl, fun z _ hz ↦ ?_⟩
      rcases lt_trichotomy z x with hn | rfl | hp
      · exact hL ⟨z, Finset.mem_filter.mpr ⟨hz, hn⟩⟩
      · exact hx hz
      · exact hU ⟨z, Finset.mem_filter.mpr ⟨hz, hp⟩⟩
