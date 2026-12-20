/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Affine
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Segments in real vector spaces

Membership in closed segments of real vector spaces, characterized by a one-parameter
affine combination, and open segments with the left endpoint removed. Half-open segments
are affine images of the two half-open unit intervals.
-/

universe u

/-- Membership in the closed segment between two points of a real vector space is
characterized by the one-parameter affine combination `α • x + (1 - α) • y`, with
`α ∈ [0, 1]`. -/
public theorem mem_segment_iff_exists_real {E : Type u} [AddCommGroup E] [Module ℝ E] {x y z : E} :
    z ∈ segment ℝ x y ↔
      ∃ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z := by
  rw [segment_symm ℝ x y, segment_eq_image ℝ y x, Set.mem_image]
  constructor
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The open segment between two points with the left endpoint removed. -/
@[expose] public def openLineSegment (x y : E) : Set E :=
  openSegment ℝ x y \ {x}

/-- For distinct endpoints, removing the left endpoint does not change the open segment. -/
public theorem openLineSegment_eq_openSegment {x y : E} (hxy : x ≠ y) :
    openLineSegment x y = openSegment ℝ x y := by
  rw [openLineSegment, Set.sdiff_singleton_eq_self]
  simpa [left_mem_openSegment_iff] using hxy

/-- For distinct endpoints, membership in the endpoint-deleted open segment is characterized
by the affine combination `α • x + (1 - α) • y` with `α ∈ (0, 1)`. -/
public theorem mem_openLineSegment_iff {x y z : E} (hxy : x ≠ y) :
    z ∈ openLineSegment x y ↔
      ∃ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z := by
  rw [openLineSegment_eq_openSegment hxy, openSegment_symm ℝ x y, openSegment_eq_image ℝ y x,
    Set.mem_image]
  constructor
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩
  · rintro ⟨α, hα, hz⟩
    exact ⟨α, hα, by simpa [add_comm] using hz⟩

/-- The endpoint-deleted open segment from a point to itself is empty. -/
public theorem openLineSegment_self (x : E) :
    openLineSegment x x = (∅ : Set E) := by
  simp [openLineSegment]

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- The half-open line segment `[x,y[` is the image of `[0,1)` under the affine line map
from `x` to `y`. -/
@[expose] public def closedOpenSegment (x y : X) : Set X :=
  AffineMap.lineMap x y '' Set.Ico (0 : ℝ) 1

/-- Membership in `closedOpenSegment x y` means lying on the affine line from `x` to `y`
with parameter in `[0,1)`. -/
public theorem mem_closedOpenSegment_iff {x y z : X} :
    z ∈ closedOpenSegment x y ↔
      ∃ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 ∧ AffineMap.lineMap x y t = z := by
  simp [closedOpenSegment]

/-- The half-open line segment `]x,y]` is the image of `(0,1]` under the affine line map
from `x` to `y`. -/
@[expose] public def openClosedSegment (x y : X) : Set X :=
  AffineMap.lineMap x y '' Set.Ioc (0 : ℝ) 1

/-- Membership in `openClosedSegment x y` means lying on the affine line from `x` to `y`
with parameter in `(0,1]`. -/
public theorem mem_openClosedSegment_iff {x y z : X} :
    z ∈ openClosedSegment x y ↔
      ∃ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 ∧ AffineMap.lineMap x y t = z := by
  simp [openClosedSegment]

/-- Reversing the endpoints exchanges the open-closed segment `]x,y]` with the
closed-open segment `[y,x[` by reflecting the affine parameter. -/
public theorem openClosedSegment_eq_closedOpenSegment (x y : X) :
    openClosedSegment x y = closedOpenSegment y x := by
  ext z
  constructor
  · intro hz
    rcases mem_openClosedSegment_iff.mp hz with ⟨t, ht, htz⟩
    refine mem_closedOpenSegment_iff.mpr ⟨1 - t, ?_, ?_⟩
    · exact (Set.sub_mem_Ico_zero_iff_right : 1 - t ∈ Set.Ico (0 : ℝ) 1 ↔
        t ∈ Set.Ioc (0 : ℝ) 1).2 ht
    · exact (AffineMap.lineMap_apply_one_sub y x t).trans htz
  · intro hz
    rcases mem_closedOpenSegment_iff.mp hz with ⟨s, hs, hsz⟩
    refine mem_openClosedSegment_iff.mpr ⟨1 - s, ?_, ?_⟩
    · exact (Set.sub_mem_Ioc_zero_iff_right : 1 - s ∈ Set.Ioc (0 : ℝ) 1 ↔
        s ∈ Set.Ico (0 : ℝ) 1).2 hs
    · exact (AffineMap.lineMap_apply_one_sub x y s).trans hsz

end

/-- If a convex set contains a point and an extrapolation past it, it contains all
intermediate extrapolations, including both endpoints. -/
public theorem Convex.lineMap_mem_of_one_le_of_le
    {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    {x z : E} (hz : z ∈ C) {μ₀ μ : ℝ} (hμ₀ : 1 < μ₀)
    (hμ₁ : 1 ≤ μ) (hμ : μ ≤ μ₀) (hmem : AffineMap.lineMap x z μ₀ ∈ C) :
    AffineMap.lineMap x z μ ∈ C := by
  let t : ℝ := (μ₀ - μ) / (μ₀ - 1)
  have hden : 0 < μ₀ - 1 := sub_pos.mpr hμ₀
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hμ) hden.le, (div_le_one hden).2 (by linarith)⟩
  have h := hC.lineMap_mem hmem hz ht
  rw [AffineMap.lineMap_lineMap_left] at h
  have hparam : 1 - (1 - t) * (1 - μ₀) = μ := by
    dsimp [t]
    field_simp [hden.ne'] <;> ring
  rwa [hparam] at h

open Filter in
/-- In a real normed space, the convex combinations with weight `1 / (n + 2)` on `x`
and complementary weight on `y` converge to the right endpoint `y`. -/
public theorem tendsto_reciprocal_convex_combination_to_right
    {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] (x y : H) :
    Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ)) • x + (1 - 1 / (n + 2 : ℝ)) • y) atTop (nhds y) := by
  have hbase : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrecip : Tendsto (fun n : ℕ ↦ 1 / (n + 2 : ℝ)) atTop (nhds (0 : ℝ)) := by
    convert hbase.comp (tendsto_add_atTop_nat 1) using 1
    funext n
    change 1 / (n + 2 : ℝ) = 1 / ((↑(n + 1) : ℝ) + 1)
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  have hline := (tendsto_const_nhds (x := y)).lineMap (tendsto_const_nhds (x := x)) hrecip
  rw [AffineMap.lineMap_apply_zero] at hline
  simpa only [AffineMap.lineMap_apply_module, add_comm] using hline

open Affine in
/-- Moving both endpoints of a chord toward the same target `a` with parameter `s`
commutes with interpolation along the chord with parameter `r`. -/
public lemma AffineMap.lineMap_lineMap_same_target
    {k V P : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AffineSpace V P]
    (x y a : P) (r s : k) :
    AffineMap.lineMap (AffineMap.lineMap x a s) (AffineMap.lineMap y a s) r =
      AffineMap.lineMap (AffineMap.lineMap x y r) a s := by
  simpa only [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_one_sub] using
    ((AffineMap.homothety a (1 - s)).apply_lineMap x y r).symm

/-- If `u` lies outside the segment from `v` to `w` and the directions `u - v` and `w - v`
are linearly independent, interpolation from `u` toward `v` with parameter in `(0, 1)`
stays outside the segment from `v` to `w`. -/
public lemma AffineMap.lineMap_notMem_segment_of_linearIndependent_sub
    {E : Type u} [AddCommGroup E] [Module ℝ E] {v w u : E} (huOutside : u ∉ segment ℝ v w)
    (hlin : LinearIndependent ℝ ![u - v, w - v]) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    AffineMap.lineMap u v s ∉ segment ℝ v w := by
  intro hSeg
  -- The slid point lies on both segments `[v, u]` and `[v, w]`, so linear independence forces it
  -- to be the common endpoint `v`.
  have huv_seg : AffineMap.lineMap u v s ∈ segment ℝ v u := by
    simpa [segment_symm] using
      (openSegment_subset_segment (𝕜 := ℝ) u v
        (lineMap_mem_openSegment (𝕜 := ℝ) u v hs))
  have hmem :
      AffineMap.lineMap u v s ∈ segment ℝ v u ∩ segment ℝ v w := ⟨huv_seg, hSeg⟩
  have hEq : AffineMap.lineMap u v s = v := by
    have hInter :
        segment ℝ v u ∩ segment ℝ v w = ({v} : Set E) :=
      segment_inter_eq_endpoint_of_linearIndependent_sub (𝕜 := ℝ) (c := v) (x := u) (y := w) hlin
    have hsingleton : AffineMap.lineMap u v s ∈ ({v} : Set E) := by
      simpa [hInter] using hmem
    simpa using hsingleton
  have hu_ne_v : u ≠ v := by
    intro hu_eq
    exact huOutside (hu_eq ▸ left_mem_segment ℝ v w)
  have hs_one : s = 1 := (AffineMap.lineMap_eq_right_iff.mp hEq).resolve_left hu_ne_v
  exact hs.2.ne hs_one

/-- A point lies in the open segment from `x` to `y` exactly when it is their affine
combination with a weight strictly between zero and one on `y`. -/
public theorem mem_openSegment_iff_exists_param
    {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {x y z : E} :
    z ∈ openSegment 𝕜 x y ↔
      ∃ t ∈ Set.Ioo (0 : 𝕜) 1, (1 - t) • x + t • y = z := by
  rw [openSegment_eq_image, Set.mem_image]

/-- A point lies in the open segment from `x` to `y` exactly when it is their
linear combination with two positive coefficients that sum to one. -/
public theorem mem_openSegment_iff_pos_coefficients
    {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {x y z : E} :
    z ∈ openSegment 𝕜 x y ↔
      ∃ a b : 𝕜, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • x + b • y = z :=
  Iff.rfl

open scoped Pointwise in
/-- Scaling the points of an open segment gives the open segment between the scaled
endpoints, including when the scalar is zero or the endpoints coincide. -/
public theorem smul_openSegment
    {𝕜 E : Type*} [CommSemiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (c : 𝕜) (x y : E) : c • openSegment 𝕜 x y = openSegment 𝕜 (c • x) (c • y) := by
  have hsmul (a : 𝕜) (v : E) : c • (a • v) = a • (c • v) := by
    rw [smul_smul, smul_smul, mul_comm c a]
  ext z
  constructor
  · rintro ⟨w, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    exact ⟨a, b, ha, hb, hab, by simp only [smul_add, hsmul a x, hsmul b y]⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a • x + b • y, ⟨a, b, ha, hb, hab, rfl⟩, by
      simp only [smul_add, hsmul a x, hsmul b y]⟩

/-- Among `r` and `1 - r`, one lies across `1 / 2` from `t`, so the
midpoint parameter `1 / 2` belongs to the scalar segment from `t` to that chosen coefficient. -/
public lemma AffineMap.exists_lineMap_eq_half_of_complement
    {r t : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ q s : ℝ, (q = r ∨ q = 1 - r) ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
      AffineMap.lineMap t q s = (1 / 2 : ℝ) := by
  rcases hr with ⟨hr0, hr1⟩
  rcases ht with ⟨ht0, ht1⟩
  -- Choose whichever of `r` or `1 - r` puts `1 / 2` in the unordered interval with `t`.
  by_cases ht_half : t ≤ (1 / 2 : ℝ)
  · by_cases hr_half : (1 / 2 : ℝ) ≤ r
    · have hmid_seg : (1 / 2 : ℝ) ∈ segment ℝ t r := by
        rw [segment_eq_uIcc]
        exact Set.mem_uIcc_of_le ht_half hr_half
      rw [segment_eq_image_lineMap (𝕜 := ℝ) t r] at hmid_seg
      rcases hmid_seg with ⟨s, hs, hs_eq⟩
      exact ⟨r, s, Or.inl rfl, hs, hs_eq⟩
    · have hr_half' : r < (1 / 2 : ℝ) := lt_of_not_ge hr_half
      have hhalf_one_sub : (1 / 2 : ℝ) ≤ 1 - r := by linarith
      have hmid_seg : (1 / 2 : ℝ) ∈ segment ℝ t (1 - r) := by
        rw [segment_eq_uIcc]
        exact Set.mem_uIcc_of_le ht_half hhalf_one_sub
      rw [segment_eq_image_lineMap (𝕜 := ℝ) t (1 - r)] at hmid_seg
      rcases hmid_seg with ⟨s, hs, hs_eq⟩
      exact ⟨1 - r, s, Or.inr rfl, hs, hs_eq⟩
  · have ht_half' : (1 / 2 : ℝ) < t := lt_of_not_ge ht_half
    by_cases hr_half : r ≤ (1 / 2 : ℝ)
    · have hmid_seg : (1 / 2 : ℝ) ∈ segment ℝ t r := by
        rw [segment_eq_uIcc]
        exact Set.mem_uIcc_of_ge hr_half ht_half'.le
      rw [segment_eq_image_lineMap (𝕜 := ℝ) t r] at hmid_seg
      rcases hmid_seg with ⟨s, hs, hs_eq⟩
      exact ⟨r, s, Or.inl rfl, hs, hs_eq⟩
    · have hr_half' : (1 / 2 : ℝ) < r := lt_of_not_ge hr_half
      have hone_sub_le : 1 - r ≤ (1 / 2 : ℝ) := by linarith
      have hmid_seg : (1 / 2 : ℝ) ∈ segment ℝ t (1 - r) := by
        rw [segment_eq_uIcc]
        exact Set.mem_uIcc_of_ge hone_sub_le ht_half'.le
      rw [segment_eq_image_lineMap (𝕜 := ℝ) t (1 - r)] at hmid_seg
      rcases hmid_seg with ⟨s, hs, hs_eq⟩
      exact ⟨1 - r, s, Or.inr rfl, hs, hs_eq⟩

/-- For a positive extrapolation step `δ`, the point `z` is a convex combination of
`z + δ • (z - x)` and `x` in a real module. -/
public lemma eq_convexCombo_pushOff
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    (x z : E) {δ : ℝ} (hδ : 0 < δ) :
    z = (1 / (1 + δ)) • (z + δ • (z - x)) + (δ / (1 + δ)) • x := by
  have hone : 1 + δ ≠ 0 := by linarith
  have hsum : 1 / (1 + δ) + δ / (1 + δ) = 1 := by
    rw [← add_div, div_self hone]
  rw [smul_add, smul_smul, one_div_mul_eq_div, smul_sub, ← add_sub_assoc,
    ← add_smul, hsum, one_smul, sub_add_cancel]

/-- A positive pair of coefficients summing to `1` yields a nonempty open segment. -/
public lemma openSegment_nonempty_of_exists_pos_add_eq_one
    {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    (hcoeff : ∃ a b : 𝕜, 0 < a ∧ 0 < b ∧ a + b = 1) (x y : E) :
    (openSegment 𝕜 x y).Nonempty := by
  obtain ⟨a, b, ha, hb, hab⟩ := hcoeff
  exact ⟨a • x + b • y, mem_openSegment_iff_pos_coefficients.mpr ⟨a, b, ha, hb, hab, rfl⟩⟩

/-- If `t > 0` and `y = z + t • (z - x)`, then `z` is in the open segment from `x` to `y`. -/
public lemma mem_openSegment_of_point_beyond
    {E : Type*} [AddCommGroup E] [Module ℝ E] {x z y : E} {t : ℝ}
    (ht : 0 < t) (hy : y = z + t • (z - x)) :
    z ∈ openSegment ℝ x y := by
  have hden : 0 < 1 + t := by linarith
  have hsum : 1 - 1 / (1 + t) = t / (1 + t) := by
    rw [sub_div' (ne_of_gt hden)]
    ring
  refine mem_openSegment_iff_exists_param.mpr ⟨1 / (1 + t), ⟨div_pos one_pos hden, ?_⟩, ?_⟩
  · exact (div_lt_one hden).2 (by linarith)
  · rw [hsum, hy, add_comm]
    exact (eq_convexCombo_pushOff x z ht).symm

/-- The affine span of a segment is the line through its endpoints. -/
public lemma affineSpan_segment_eq_line {E : Type*} [AddCommGroup E] [Module ℝ E] (u v : E) :
    affineSpan ℝ (segment ℝ u v) = line[ℝ, u, v] := by
  rw [← convexHull_pair, affineSpan_convexHull]

/-- The denominator in the two-between computation lies in `(0,1)`. -/
private lemma den_two_between {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ioo (0 : ℝ) 1)
    (ht2 : t2 ∈ Set.Ioo (0 : ℝ) 1) :
    0 < t1 + t2 - t1 * t2 ∧ t1 + t2 - t1 * t2 < 1 := by
  have ht1pos : 0 < t1 := ht1.1
  have ht1lt : t1 < 1 := ht1.2
  have ht2pos : 0 < t2 := ht2.1
  have ht2lt : t2 < 1 := ht2.2
  have h1mt1 : 0 < 1 - t1 := by linarith
  have h1mt2 : 0 < 1 - t2 := by linarith
  have hdenpos' : 0 < t1 + (1 - t1) * t2 := by
    have hpos : 0 < (1 - t1) * t2 := mul_pos h1mt1 ht2pos
    exact add_pos ht1pos hpos
  have hdenpos : 0 < t1 + t2 - t1 * t2 := by
    have hdeneq : t1 + t2 - t1 * t2 = t1 + (1 - t1) * t2 := by ring
    simpa [hdeneq] using hdenpos'
  have hdenlt : t1 + t2 - t1 * t2 < 1 := by
    have hdeneq : 1 - (t1 + t2 - t1 * t2) = (1 - t1) * (1 - t2) := by ring
    have hpos : 0 < (1 - t1) * (1 - t2) := mul_pos h1mt1 h1mt2
    have : 0 < 1 - (t1 + t2 - t1 * t2) := by simpa [hdeneq] using hpos
    linarith
  exact ⟨hdenpos, hdenlt⟩

/-- Solve for `y` from two `lineMap` relations by eliminating the middle point. -/
private lemma lineMap_solve_y_of_two_between {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y u v : E} {t1 t2 : ℝ}
    (hx : x = AffineMap.lineMap y u t1) (hy : y = AffineMap.lineMap x v t2)
    (hden : t1 + t2 - t1 * t2 ≠ 0) :
    y = AffineMap.lineMap u v (t2 / (t1 + t2 - t1 * t2)) := by
  set den : ℝ := t1 + t2 - t1 * t2
  have hden' : den ≠ 0 := by
    simpa [den] using hden
  have hx' : x = (1 - t1) • y + t1 • u := by
    simpa [AffineMap.lineMap_apply_module] using hx
  have hy' : y = (1 - t2) • x + t2 • v := by
    simpa [AffineMap.lineMap_apply_module] using hy
  have hy'' :
      y = ((1 - t2) * (1 - t1)) • y + ((1 - t2) * t1) • u + t2 • v := by
    calc
      y = (1 - t2) • x + t2 • v := hy'
      _ = (1 - t2) • ((1 - t1) • y + t1 • u) + t2 • v := by simp [hx']
      _ = ((1 - t2) * (1 - t1)) • y + ((1 - t2) * t1) • u + t2 • v := by
        simp [smul_add, smul_smul, mul_comm, add_assoc]
  have hy_sub :
      y - ((1 - t2) * (1 - t1)) • y = ((1 - t2) * t1) • u + t2 • v := by
    calc
      y - ((1 - t2) * (1 - t1)) • y =
          (((1 - t2) * (1 - t1)) • y + ((1 - t2) * t1) • u + t2 • v) -
            ((1 - t2) * (1 - t1)) • y := by
        nth_rewrite 1 [hy'']
        rfl
      _ = ((1 - t2) * t1) • u + t2 • v := by
        abel
  have hdeneq' : den = 1 - (1 - t2) * (1 - t1) := by
    have : t1 + t2 - t1 * t2 = 1 - (1 - t2) * (1 - t1) := by ring
    simpa [den] using this
  have hdeneq : den • y = ((1 - t2) * t1) • u + t2 • v := by
    calc
      den • y = (1 - (1 - t2) * (1 - t1)) • y := by simp [hdeneq']
      _ = y - ((1 - t2) * (1 - t1)) • y := by
        simpa [one_smul] using
          (sub_smul (1 : ℝ) ((1 - t2) * (1 - t1)) y)
      _ = ((1 - t2) * t1) • u + t2 • v := hy_sub
  have hdeneq2 : den • (y - u) = t2 • (v - u) := by
    calc
      den • (y - u) = den • y - den • u := by simp [smul_sub]
      _ = ((1 - t2) * t1) • u + t2 • v - den • u := by
        simp [hdeneq]
      _ = t2 • (v - u) := by
        have hcoef : (1 - t2) * t1 - den = -t2 := by
          have : (1 - t2) * t1 - (t1 + t2 - t1 * t2) = -t2 := by ring
          simpa [den] using this
        calc
          ((1 - t2) * t1) • u + t2 • v - den • u =
              t2 • v + (((1 - t2) * t1) • u - den • u) := by
            abel
          _ = t2 • v + (((1 - t2) * t1 - den) • u) := by
            rw [← sub_smul ((1 - t2) * t1) den u]
          _ = t2 • v + (-t2) • u := by
            simp [hcoef]
          _ = t2 • v - t2 • u := by
            simp [sub_eq_add_neg, neg_smul]
          _ = t2 • (v - u) := by
            simp [sub_eq_add_neg]
  have hyu : y - u = (t2 / den) • (v - u) := by
    calc
      y - u = (1 / den) • (den • (y - u)) := by
        simp [smul_smul, one_div, hden']
      _ = (1 / den) • (t2 • (v - u)) := by simp [hdeneq2]
      _ = (t2 / den) • (v - u) := by
        simp [smul_smul, div_eq_mul_inv, mul_comm]
  have hyu' : y = (t2 / den) • (v - u) + u := (sub_eq_iff_eq_add).1 hyu
  simpa [AffineMap.lineMap_apply_module', den] using hyu'

/-- Solve for `x` from two `lineMap` relations by substituting the computed `y`. -/
private lemma lineMap_solve_x_of_two_between {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y u v : E} {t1 t2 : ℝ}
    (hx : x = AffineMap.lineMap y u t1) (hy : y = AffineMap.lineMap x v t2)
    (hden : t1 + t2 - t1 * t2 ≠ 0) :
    x = AffineMap.lineMap u v (((1 - t1) * t2) / (t1 + t2 - t1 * t2)) := by
  set den : ℝ := t1 + t2 - t1 * t2
  have hy' : y = AffineMap.lineMap u v (t2 / den) := by
    have := lineMap_solve_y_of_two_between (hx := hx) (hy := hy) (hden := hden)
    simpa [den] using this
  have hyu : y = (t2 / den) • (v - u) + u := by
    simpa [AffineMap.lineMap_apply_module'] using hy'
  have hx' : x = t1 • (u - y) + y := by
    simpa [AffineMap.lineMap_apply_module'] using hx
  have huy : u - y = - (t2 / den) • (v - u) := by
    calc
      u - y = u - ((t2 / den) • (v - u) + u) := by simp [hyu]
      _ = u - (t2 / den) • (v - u) - u := by
        simp
      _ = - (t2 / den) • (v - u) := by
        simp [sub_eq_add_neg, add_assoc]
        abel_nf
  have hxcalc : x = ((1 - t1) * (t2 / den)) • (v - u) + u := by
    calc
      x = t1 • (u - y) + y := hx'
      _ = t1 • (-(t2 / den) • (v - u)) + ((t2 / den) • (v - u) + u) := by
        rw [huy, hyu]
      _ = (-(t1 * (t2 / den))) • (v - u) + (t2 / den) • (v - u) + u := by
        simp [smul_neg, smul_smul, add_assoc]
      _ = ((t2 / den) - t1 * (t2 / den)) • (v - u) + u := by
        calc
          (-(t1 * (t2 / den))) • (v - u) + (t2 / den) • (v - u) + u =
              (t2 / den) • (v - u) - (t1 * (t2 / den)) • (v - u) + u := by
            simp [sub_eq_add_neg, add_assoc, add_comm]
          _ = ((t2 / den) - t1 * (t2 / den)) • (v - u) + u := by
            rw [← sub_smul (t2 / den) (t1 * (t2 / den)) (v - u)]
      _ = ((1 - t1) * (t2 / den)) • (v - u) + u := by
        have hcoef : (t2 / den) - t1 * (t2 / den) = (1 - t1) * (t2 / den) := by ring
        simp [hcoef]
  have hcoef : (1 - t1) * (t2 / den) = ((1 - t1) * t2) / den := by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have hxcalc' : x = (((1 - t1) * t2) / den) • (v - u) + u := by
    have hxcalc'': x = ((1 - t1) * (t2 / den)) • (v - u) + u := hxcalc
    simp [hcoef] at hxcalc''
    exact hxcalc''
  simpa [AffineMap.lineMap_apply_module', den] using hxcalc'

/-- If `x` is between `y` and `u`, and `y` is between `x` and `v`, then both lie between `u` and `v`. -/
public lemma openSegment_of_two_between_relations {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y u v : E}
    (hx : x ∈ openSegment ℝ y u) (hy : y ∈ openSegment ℝ x v) :
    x ∈ openSegment ℝ u v ∧ y ∈ openSegment ℝ u v := by
  have hx' : x ∈ AffineMap.lineMap y u '' Set.Ioo (0 : ℝ) 1 := by
    simpa [openSegment_eq_image_lineMap (𝕜 := ℝ)] using hx
  rcases hx' with ⟨t1, ht1, hxdef⟩
  have hy' : y ∈ AffineMap.lineMap x v '' Set.Ioo (0 : ℝ) 1 := by
    simpa [openSegment_eq_image_lineMap (𝕜 := ℝ)] using hy
  rcases hy' with ⟨t2, ht2, hydef⟩
  have hxdef' : x = AffineMap.lineMap y u t1 := by
    simpa using hxdef.symm
  have hydef' : y = AffineMap.lineMap x v t2 := by
    simpa using hydef.symm
  set den : ℝ := t1 + t2 - t1 * t2
  have hdenpos : 0 < den := (den_two_between ht1 ht2).1
  have hdenne : den ≠ 0 := ne_of_gt hdenpos
  have hyline :
      y = AffineMap.lineMap u v (t2 / den) := by
    have hdenne' : t1 + t2 - t1 * t2 ≠ 0 := by simpa [den] using hdenne
    have := lineMap_solve_y_of_two_between (hx := hxdef') (hy := hydef') (hden := hdenne')
    simpa [den] using this
  have hxline :
      x = AffineMap.lineMap u v (((1 - t1) * t2) / den) := by
    have hdenne' : t1 + t2 - t1 * t2 ≠ 0 := by simpa [den] using hdenne
    have := lineMap_solve_x_of_two_between (hx := hxdef') (hy := hydef') (hden := hdenne')
    simpa [den] using this
  have ht1pos : 0 < t1 := ht1.1
  have ht2pos : 0 < t2 := ht2.1
  have h1mt1 : 0 < 1 - t1 := by linarith [ht1.2]
  have h1mt2 : 0 < 1 - t2 := by linarith [ht2.2]
  have hden_gt_t2 : t2 < den := by
    have hdeneq : den = t2 + t1 * (1 - t2) := by
      have : t1 + t2 - t1 * t2 = t2 + t1 * (1 - t2) := by ring
      simpa [den] using this
    have hpos : 0 < t1 * (1 - t2) := mul_pos ht1pos h1mt2
    linarith [hdeneq, hpos]
  have hnum_lt : (1 - t1) * t2 < den := by
    have hdeneq : den = (1 - t1) * t2 + t1 := by
      have : t1 + t2 - t1 * t2 = (1 - t1) * t2 + t1 := by ring
      simpa [den] using this
    linarith [hdeneq, ht1pos]
  have hyparam : t2 / den ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos ht2pos hdenpos, ?_⟩
    have : t2 < den := by simpa [one_mul] using hden_gt_t2
    exact (div_lt_one hdenpos).2 this
  have hxparam : ((1 - t1) * t2) / den ∈ Set.Ioo (0 : ℝ) 1 := by
    have hnum_pos : 0 < (1 - t1) * t2 := mul_pos h1mt1 ht2pos
    refine ⟨div_pos hnum_pos hdenpos, ?_⟩
    have : (1 - t1) * t2 < den := by simpa [one_mul] using hnum_lt
    exact (div_lt_one hdenpos).2 this
  have hxmem : x ∈ openSegment ℝ u v := by
    refine (openSegment_eq_image_lineMap (𝕜 := ℝ) u v).symm ▸ ?_
    exact ⟨((1 - t1) * t2) / den, hxparam, hxline.symm⟩
  have hymem : y ∈ openSegment ℝ u v := by
    refine (openSegment_eq_image_lineMap (𝕜 := ℝ) u v).symm ▸ ?_
    exact ⟨t2 / den, hyparam, hyline.symm⟩
  exact ⟨hxmem, hymem⟩

/-- A line segment in Euclidean space is bounded. -/
public lemma isBounded_segment {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    Bornology.IsBounded (segment ℝ x₁ x₂) := by
  have h1 : Bornology.IsBounded ({x₁} : Set (EuclideanSpace ℝ (Fin n))) :=
    Bornology.isBounded_singleton
  have h2 : Bornology.IsBounded ({x₂} : Set (EuclideanSpace ℝ (Fin n))) :=
    Bornology.isBounded_singleton
  have h12 : Bornology.IsBounded
      (({x₁} : Set (EuclideanSpace ℝ (Fin n))) ∪ {x₂}) := h1.union h2
  have hpair : Bornology.IsBounded ({x₁, x₂} : Set (EuclideanSpace ℝ (Fin n))) := by
    simpa [Set.union_singleton, Set.pair_comm] using h12
  have hconv :
      Bornology.IsBounded (convexHull ℝ ({x₁, x₂} : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isBounded_convexHull
        (s := ({x₁, x₂} : Set (EuclideanSpace ℝ (Fin n)))).2 hpair)
  simpa [convexHull_pair] using hconv
