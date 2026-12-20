/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.Segment

/-!
# Edges and the midpoint criterion

`IsEdgeOf` identifies the convex extreme subsets whose affine span has dimension one. For a
segment with distinct endpoints, the edge condition reduces to extremality. In a convex subset
of a finite-dimensional real coordinate space, the segment between two distinct extreme points
is extreme exactly when its midpoint lies on no chord with both endpoints outside the segment.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 3.18.
-/

public section

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- An edge of `P` is a one-dimensional convex extreme subset of `P`. -/
structure IsEdgeOf (P F : Set E) : Prop where
  /-- The carrier of an edge is convex. -/
  convex : Convex ℝ F
  /-- The subset `F` is extreme in `P`. -/
  isExtreme : IsExtreme ℝ P F
  /-- The direction of the affine span of `F` is one-dimensional. -/
  finrank_direction_eq_one : Module.finrank ℝ (affineSpan ℝ F).direction = 1

/-- A convex extreme subset of `P` whose affine-span direction is one-dimensional
is an edge of `P`. -/
def IsEdgeOf.of_convex_isExtreme {P F : Set E}
    (hconvex : Convex ℝ F) (hextreme : IsExtreme ℝ P F)
    (hdim : Module.finrank ℝ (affineSpan ℝ F).direction = 1) : IsEdgeOf P F :=
  ⟨hconvex, hextreme, hdim⟩

/-- An edge is, in particular, an extreme subset. -/
theorem IsEdgeOf.toIsExtreme {P F : Set E} (h : IsEdgeOf P F) : IsExtreme ℝ P F :=
  h.isExtreme

/-- An edge is a convex extreme subset whose affine-span direction has dimension one. -/
theorem isEdgeOf_iff (P F : Set E) :
    IsEdgeOf P F ↔ Convex ℝ F ∧ IsExtreme ℝ P F ∧
      Module.finrank ℝ (affineSpan ℝ F).direction = 1 := by
  constructor
  · intro h
    exact ⟨h.convex, h.isExtreme, h.finrank_direction_eq_one⟩
  · rintro ⟨hconvex, hextreme, hdim⟩
    exact IsEdgeOf.of_convex_isExtreme hconvex hextreme hdim

/-- A segment with distinct endpoints is an edge of `P` exactly when it is extreme in `P`. -/
theorem IsEdgeOf.segment_iff {P : Set E} {v w : E} (hvw : v ≠ w) :
    IsEdgeOf P (segment ℝ v w) ↔ IsExtreme ℝ P (segment ℝ v w) := by
  constructor
  · intro h
    exact h.isExtreme
  · intro h
    refine ⟨convex_segment _ _, h, ?_⟩
    rw [direction_affineSpan, vectorSpan_segment]
    simpa using finrank_span_singleton (vsub_ne_zero.2 hvw.symm)

/-- The edge condition on a segment is symmetric in its endpoints. -/
theorem IsEdgeOf.segment_symm {P : Set E} {v w : E} :
    IsEdgeOf P (segment ℝ v w) ↔ IsEdgeOf P (segment ℝ w v) := by
  rw [_root_.segment_symm ℝ v w]

/-- If the segment from `v` to `w` is extreme in `P`, its midpoint lies on no closed segment
joining two points of `P` outside the segment from `v` to `w`. -/
lemma IsExtreme.midpoint_notMem_segment_of_mem_sdiff
    {P : Set E} {v w : E}
    (hExtreme : IsExtreme ℝ P (segment ℝ v w)) :
    ∀ x ∈ P \ segment ℝ v w, ∀ y ∈ P \ segment ℝ v w, midpoint ℝ v w ∉ segment ℝ x y := by
  intro x hx y hy hmid_xy
  rcases hx with ⟨hxP, hxOutside⟩
  rcases hy with ⟨hyP, hyOutside⟩
  have hmid_seg : midpoint ℝ v w ∈ segment ℝ v w := midpoint_mem_segment (𝕜 := ℝ) v w
  have hx_ne : x ≠ midpoint ℝ v w := by
    intro hx_mid
    exact hxOutside (hx_mid ▸ hmid_seg)
  have hy_ne : y ≠ midpoint ℝ v w := by
    intro hy_mid
    exact hyOutside (hy_mid ▸ hmid_seg)
  -- The midpoint lies strictly between `x` and `y`, so extremality forces `x` into the segment.
  have hmid_open : midpoint ℝ v w ∈ openSegment ℝ x y :=
    mem_openSegment_of_ne_left_right hx_ne hy_ne hmid_xy
  have hx_seg : x ∈ segment ℝ v w :=
    hExtreme.left_mem_of_mem_openSegment hxP hyP hmid_seg hmid_open
  exact hxOutside hx_seg

/-- For distinct extreme points `v` and `w` of `P`, no point of `P` on their affine line
has a line-map parameter strictly below zero or above one. -/
lemma Set.extremePoints_forbid_lineMap_outside
    {P : Set E} {v w u : E}
    (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ) (hvw : v ≠ w)
    (huP : u ∈ P) {a : ℝ} (hu : u = AffineMap.lineMap v w a) (ha : a < 0 ∨ 1 < a) :
    False := by
  rcases ha with ha | ha
  · -- A negative coefficient puts `v` strictly between `u` and `w`, contradicting extremality.
    have hs : -a / (1 - a) ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · have hden : 0 < 1 - a := by linarith
        exact div_pos (by linarith) hden
      · have hden : 0 < 1 - a := by linarith
        have hne : 1 - a ≠ 0 := ne_of_gt hden
        have hlt : -a / (1 - a) < 1 := by
          field_simp [hne]
          linarith
        exact hlt
    have hv_open : v ∈ openSegment ℝ u w := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨-a / (1 - a), hs, ?_⟩
      rw [hu, AffineMap.lineMap_lineMap_left]
      have hne : 1 - a ≠ 0 := by linarith
      have hparam : 1 - (1 - -a / (1 - a)) * (1 - a) = (0 : ℝ) := by
        field_simp [hne]
        ring
      rw [hparam, AffineMap.lineMap_apply_zero]
    have hu_eq_v : u = v := (mem_extremePoints_iff_left.mp hv).2 u huP w hw.1 hv_open
    have hu_line_eq : AffineMap.lineMap v w a = v := by
      rw [← hu, hu_eq_v]
    have ha_zero : a = 0 :=
      (AffineMap.lineMap_eq_left_iff.mp hu_line_eq).resolve_left hvw
    linarith
  · -- A coefficient beyond `1` puts `w` strictly between `v` and `u`, contradicting extremality.
    have hs : 1 / a ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · have ha_pos : 0 < a := by linarith
        exact one_div_pos.mpr ha_pos
      · have ha_pos : 0 < a := by linarith
        have hlt : 1 / a < 1 := by
          field_simp [ha_pos.ne']
          linarith
        exact hlt
    have hw_open : w ∈ openSegment ℝ v u := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨1 / a, hs, ?_⟩
      rw [hu, AffineMap.lineMap_lineMap_right]
      have hne : a ≠ 0 := by linarith
      have hparam : (1 / a) * a = (1 : ℝ) := by
        field_simp [hne]
      rw [hparam, AffineMap.lineMap_apply_one]
    have hv_eq_w : v = w := (mem_extremePoints_iff_left.mp hw).2 v hv.1 u huP hw_open
    exact hvw hv_eq_w

/-- If `v` and `w` are distinct extreme points of `P` and `u ∈ P` lies outside their segment,
the directions `u - v` and `w - v` are linearly independent. -/
lemma Set.linearIndependent_sub_of_mem_sdiff_segment
    {n : ℕ} {P : Set (Fin n → ℝ)} {v w u : Fin n → ℝ}
    (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ) (hvw : v ≠ w)
    (huP : u ∈ P) (huOutside : u ∉ segment ℝ v w) :
    LinearIndependent ℝ ![u - v, w - v] := by
  -- Extremality excludes collinearity with the outside point.
  have hpair : LinearIndependent ℝ ![w - v, u - v] := by
    apply (LinearIndependent.pair_iff' (by simpa using sub_ne_zero.mpr hvw.symm)).2
    intro a ha
    have hu_line : u = AffineMap.lineMap v w a := by
      ext i
      have hai := congrArg (fun p => p i) ha
      simp [AffineMap.lineMap_apply_module] at hai ⊢
      linarith
    have haOutside : a < 0 ∨ 1 < a := by
      by_contra haIcc
      have haIcc' : a ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · by_contra ha0
          exact haIcc (Or.inl (lt_of_not_ge ha0))
        · by_contra ha1
          exact haIcc (Or.inr (lt_of_not_ge ha1))
      exact huOutside (hu_line ▸ lineMap_mem_segment (𝕜 := ℝ) v w haIcc')
    exact
      (Set.extremePoints_forbid_lineMap_outside
        hv hw hvw huP hu_line haOutside).elim
  simpa using (LinearIndependent.pair_symm_iff.mp hpair)

/-- If the open segment from `x` to `y` in `P` meets the open segment between two distinct
extreme points of `P`, and `x` lies outside the closed extreme-point segment, then `y`
also lies outside it. -/
lemma Set.notMem_segment_of_openSegment_inter
    {n : ℕ} {P : Set (Fin n → ℝ)} {v w x y z : Fin n → ℝ}
    (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ) (hvw : v ≠ w)
    (hzSeg : z ∈ openSegment ℝ v w) (hzChord : z ∈ openSegment ℝ x y)
    (hxP : x ∈ P) (hyP : y ∈ P) (hxOutside : x ∉ segment ℝ v w) :
    y ∉ segment ℝ v w := by
  intro hySeg
  -- If `y` were on the edge, then the chord equality would force `x` onto the same line, which
  -- the extreme-point obstruction forbids.
  rw [openSegment_eq_image_lineMap] at hzSeg hzChord
  rw [segment_eq_image_lineMap] at hySeg
  rcases hzSeg with ⟨t, ht, hzvw⟩
  rcases hzChord with ⟨r, hr, hzxy⟩
  rcases hySeg with ⟨b, hb, hyLine⟩
  have hr_ne : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hr.2))
  let a : ℝ := (t - r * b) / (1 - r)
  have hxLine : x = AffineMap.lineMap v w a := by
    ext i
    have hzvw_i : (1 - t) * v i + t * w i = z i := by
      simpa [AffineMap.lineMap_apply_module] using congrArg (fun p => p i) hzvw
    have hzxy_i : (1 - r) * x i + r * y i = z i := by
      simpa [AffineMap.lineMap_apply_module] using congrArg (fun p => p i) hzxy
    have hy_i : y i = (1 - b) * v i + b * w i := by
      simpa [AffineMap.lineMap_apply_module] using (congrArg (fun p => p i) hyLine).symm
    have hz_eq :
        (1 - r) * x i + r * ((1 - b) * v i + b * w i) = (1 - t) * v i + t * w i := by
      calc
        (1 - r) * x i + r * ((1 - b) * v i + b * w i)
            = (1 - r) * x i + r * y i := by rw [hy_i]
        _ = z i := hzxy_i
        _ = (1 - t) * v i + t * w i := hzvw_i.symm
    have hMul :
        (1 - r) * x i = ((1 - r) - (t - r * b)) * v i + (t - r * b) * w i := by
      nlinarith [hz_eq]
    have hLineMul :
        (AffineMap.lineMap v w a) i * (1 - r) =
          ((1 - r) - (t - r * b)) * v i + (t - r * b) * w i := by
      simp [AffineMap.lineMap_apply_module, a]
      field_simp [a, hr_ne]
    have hEqMul : x i * (1 - r) = (AffineMap.lineMap v w a) i * (1 - r) := by
      calc
        x i * (1 - r) = ((1 - r) - (t - r * b)) * v i + (t - r * b) * w i := by
          simpa [mul_comm] using hMul
        _ = (AffineMap.lineMap v w a) i * (1 - r) := hLineMul.symm
    have hEqMulLeft : (1 - r) * x i = (1 - r) * (AffineMap.lineMap v w a) i := by
      simpa [mul_comm] using hEqMul
    exact (mul_right_inj' hr_ne).mp hEqMulLeft
  have haOutside : a < 0 ∨ 1 < a := by
    by_contra haIcc
    have haIcc' : a ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · by_contra ha0
        exact haIcc (Or.inl (lt_of_not_ge ha0))
      · by_contra ha1
        exact haIcc (Or.inr (lt_of_not_ge ha1))
    exact hxOutside (hxLine ▸ lineMap_mem_segment (𝕜 := ℝ) v w haIcc')
  exact
    Set.extremePoints_forbid_lineMap_outside
      hv hw hvw hxP hxLine haOutside

/-- If an open chord between two points of a convex set `P` meets the open segment between
two distinct extreme points and both chord endpoints lie outside the closed extreme-point
segment, sliding toward an extreme point gives a closed chord through the midpoint whose
endpoints are still in `P` and outside that segment. -/
lemma Convex.exists_midpoint_chord_of_openSegment_inter
    {n : ℕ} {P : Set (Fin n → ℝ)} {v w x y z : Fin n → ℝ}
    (hconvexP : Convex ℝ P) (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ)
    (hvw : v ≠ w) (hzSeg : z ∈ openSegment ℝ v w) (hzChord : z ∈ openSegment ℝ x y)
    (hxP : x ∈ P) (hyP : y ∈ P) (hxOutside : x ∉ segment ℝ v w) (hyOutside : y ∉ segment ℝ v w) :
    ∃ x' y', x' ∈ P \ segment ℝ v w ∧ y' ∈ P \ segment ℝ v w ∧
      midpoint ℝ v w ∈ segment ℝ x' y' := by
  rw [openSegment_eq_image_lineMap] at hzSeg hzChord
  rcases hzSeg with ⟨t, ht, hzvw⟩
  rcases hzChord with ⟨r, hr, hzxy⟩
  by_cases ht_half : t = (1 / 2 : ℝ)
  · -- If `z` is already the midpoint of the edge, the original outside chord is enough.
    refine ⟨x, y, ⟨hxP, hxOutside⟩, ⟨hyP, hyOutside⟩, ?_⟩
    have hhalf : (⅟2 : ℝ) = (1 / 2 : ℝ) := by norm_num
    have hmid_eq : midpoint ℝ v w = z := by
      simpa [midpoint, hhalf, ht_half] using hzvw
    rw [hmid_eq]
    rw [segment_eq_image_lineMap]
    exact ⟨r, ⟨hr.1.le, hr.2.le⟩, hzxy⟩
  · have ht_lt_or_gt : t < (1 / 2 : ℝ) ∨ (1 / 2 : ℝ) < t := lt_or_gt_of_ne ht_half
    rcases ht_lt_or_gt with ht_lt | ht_gt
    · -- Slide both endpoints toward `w`, because the midpoint lies strictly between `z` and `w`.
      have hhalf_open : (1 / 2 : ℝ) ∈ openSegment ℝ t 1 := by
        rw [openSegment_eq_Ioo ht.2]
        exact ⟨ht_lt, by norm_num⟩
      rw [openSegment_eq_image_lineMap] at hhalf_open
      rcases hhalf_open with ⟨s, hs, hs_eq⟩
      let x' : Fin n → ℝ := AffineMap.lineMap x w s
      let y' : Fin n → ℝ := AffineMap.lineMap y w s
      have hmid_eq : midpoint ℝ v w = AffineMap.lineMap z w s := by
        have hhalf : (⅟2 : ℝ) = (1 / 2 : ℝ) := by norm_num
        have hs_map := congrArg (AffineMap.lineMap v w) hs_eq
        simpa [midpoint, hhalf, hzvw] using hs_map.symm
      have hx'P : x' ∈ P := by
        exact hconvexP.segment_subset hxP hw.1
          (lineMap_mem_segment (𝕜 := ℝ) x w ⟨hs.1.le, hs.2.le⟩)
      have hy'P : y' ∈ P := by
        exact hconvexP.segment_subset hyP hw.1
          (lineMap_mem_segment (𝕜 := ℝ) y w ⟨hs.1.le, hs.2.le⟩)
      have hxLin :
          LinearIndependent ℝ ![x - w, v - w] := by
        simpa [segment_symm] using
          (Set.linearIndependent_sub_of_mem_sdiff_segment
            (v := w) (w := v) hw hv (Ne.symm hvw) hxP (by simpa [segment_symm] using hxOutside))
      have hyLin :
          LinearIndependent ℝ ![y - w, v - w] := by
        simpa [segment_symm] using
          (Set.linearIndependent_sub_of_mem_sdiff_segment
            (v := w) (w := v) hw hv (Ne.symm hvw) hyP (by simpa [segment_symm] using hyOutside))
      have hx'Outside : x' ∉ segment ℝ v w := by
        have hx'Outside' :
            x' ∉ segment ℝ w v :=
          AffineMap.lineMap_notMem_segment_of_linearIndependent_sub
            (v := w) (w := v) (u := x) (by simpa [segment_symm] using hxOutside) hxLin hs
        simpa [segment_symm, x'] using hx'Outside'
      have hy'Outside : y' ∉ segment ℝ v w := by
        have hy'Outside' :
            y' ∉ segment ℝ w v :=
          AffineMap.lineMap_notMem_segment_of_linearIndependent_sub
            (v := w) (w := v) (u := y) (by simpa [segment_symm] using hyOutside) hyLin hs
        simpa [segment_symm, y'] using hy'Outside'
      refine ⟨x', y', ⟨hx'P, hx'Outside⟩, ⟨hy'P, hy'Outside⟩, ?_⟩
      rw [segment_eq_image_lineMap]
      refine ⟨r, ⟨hr.1.le, hr.2.le⟩, ?_⟩
      calc
        AffineMap.lineMap x' y' r = AffineMap.lineMap z w s := by
          simpa [x', y', hzxy] using (AffineMap.lineMap_lineMap_same_target x y w r s)
        _ = midpoint ℝ v w := hmid_eq.symm
    · -- Slide both endpoints toward `v`, because the midpoint lies strictly between `z` and `v`.
      have hhalf_open : (1 / 2 : ℝ) ∈ openSegment ℝ t 0 := by
        rw [openSegment_symm, openSegment_eq_Ioo ht.1]
        exact ⟨by norm_num, ht_gt⟩
      rw [openSegment_eq_image_lineMap] at hhalf_open
      rcases hhalf_open with ⟨s, hs, hs_eq⟩
      let x' : Fin n → ℝ := AffineMap.lineMap x v s
      let y' : Fin n → ℝ := AffineMap.lineMap y v s
      have hmid_eq : midpoint ℝ v w = AffineMap.lineMap z v s := by
        have hhalf : (⅟2 : ℝ) = (1 / 2 : ℝ) := by norm_num
        have hs_map := congrArg (AffineMap.lineMap v w) hs_eq
        simpa [midpoint, hhalf, hzvw] using hs_map.symm
      have hx'P : x' ∈ P := by
        exact hconvexP.segment_subset hxP hv.1
          (lineMap_mem_segment (𝕜 := ℝ) x v ⟨hs.1.le, hs.2.le⟩)
      have hy'P : y' ∈ P := by
        exact hconvexP.segment_subset hyP hv.1
          (lineMap_mem_segment (𝕜 := ℝ) y v ⟨hs.1.le, hs.2.le⟩)
      have hxLin :
          LinearIndependent ℝ ![x - v, w - v] :=
        Set.linearIndependent_sub_of_mem_sdiff_segment hv hw hvw hxP hxOutside
      have hyLin :
          LinearIndependent ℝ ![y - v, w - v] :=
        Set.linearIndependent_sub_of_mem_sdiff_segment hv hw hvw hyP hyOutside
      have hx'Outside : x' ∉ segment ℝ v w := by
        simpa [x'] using
          (AffineMap.lineMap_notMem_segment_of_linearIndependent_sub
            (v := v) (w := w) (u := x) hxOutside hxLin hs)
      have hy'Outside : y' ∉ segment ℝ v w := by
        simpa [y'] using
          (AffineMap.lineMap_notMem_segment_of_linearIndependent_sub
            (v := v) (w := w) (u := y) hyOutside hyLin hs)
      refine ⟨x', y', ⟨hx'P, hx'Outside⟩, ⟨hy'P, hy'Outside⟩, ?_⟩
      rw [segment_eq_image_lineMap]
      refine ⟨r, ⟨hr.1.le, hr.2.le⟩, ?_⟩
      calc
        AffineMap.lineMap x' y' r = AffineMap.lineMap z v s := by
          simpa [x', y', hzxy] using (AffineMap.lineMap_lineMap_same_target x y v r s)
        _ = midpoint ℝ v w := hmid_eq.symm

/-- The segment between two distinct extreme points of a convex set `P` is extreme in `P`
exactly when its midpoint lies on no closed chord whose endpoints are in `P` outside
that segment. -/
lemma Convex.isExtreme_segment_iff_midpoint_notMem_segment
    {n : ℕ} {P : Set (Fin n → ℝ)} {v w : Fin n → ℝ}
    (hconvexP : Convex ℝ P) (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ)
    (hvw : v ≠ w) :
    IsExtreme ℝ P (segment ℝ v w) ↔
      ∀ x ∈ P \ segment ℝ v w, ∀ y ∈ P \ segment ℝ v w, midpoint ℝ v w ∉ segment ℝ x y := by
  constructor
  · intro hExtreme
    -- The forward implication is the direct extremality contradiction at the midpoint.
    exact IsExtreme.midpoint_notMem_segment_of_mem_sdiff hExtreme
  · intro hmidpoint
    refine ⟨hconvexP.segment_subset hv.1 hw.1, ?_⟩
    intro x hxP y hyP z hzSeg hzOpen
    rw [← insert_endpoints_openSegment (𝕜 := ℝ) v w, Set.mem_insert_iff, Set.mem_insert_iff] at hzSeg
    rcases hzSeg with hzv | hzSeg
    · -- If the witness point is `v`, extremality of the vertex forces the left endpoint to be `v`.
      subst z
      have hx_eq : x = v := (mem_extremePoints_iff_left.mp hv).2 x hxP y hyP <| by
        simpa using hzOpen
      simpa [hx_eq] using left_mem_segment (𝕜 := ℝ) v w
    rcases hzSeg with hzw | hzInterior
    · -- The symmetric endpoint case is handled by the same extreme-point criterion at `w`.
      subst z
      have hx_eq : x = w := (mem_extremePoints_iff_left.mp hw).2 x hxP y hyP <| by
        simpa using hzOpen
      simpa [hx_eq, segment_symm] using left_mem_segment (𝕜 := ℝ) w v
    · -- An outside chord through the interior yields one through the midpoint.
      by_contra hxOutside
      have hyOutside :
          y ∉ segment ℝ v w :=
        Set.notMem_segment_of_openSegment_inter
          hv hw hvw hzInterior hzOpen hxP hyP hxOutside
      rcases
          Convex.exists_midpoint_chord_of_openSegment_inter
            hconvexP hv hw hvw hzInterior hzOpen hxP hyP hxOutside hyOutside with
        ⟨x', y', hx', hy', hmid⟩
      exact hmidpoint x' hx' y' hy' hmid
