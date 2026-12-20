/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.MixedInteger
public import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lattice points on segments

Reflection about the midpoint of a segment with integer endpoints preserves
lattice points. It gives an interior lattice point in the first half whenever
there is one anywhere in the interior, and a point strictly before the midpoint
when there are two distinct interior lattice points. If the relative interior
contains exactly one lattice point, it is the midpoint and the endpoint
difference is twice an integer vector.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

public section

open scoped IntegerVectorNotation

/-- Reflecting an integral
open-segment point across the midpoint of integral endpoints normalizes its parameter to the first
half of the segment. -/
lemma integralSegmentPoint_normalize_le_half
    {d : ℕ} {p q x : Fin d → ℝ} {r : ℝ}
    (hp : p ∈ ℤ^d) (hq : q ∈ ℤ^d) (hx : x ∈ ℤ^d)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hxline : x = AffineMap.lineMap p q r) :
    ∃ x' : Fin d → ℝ, ∃ r' : ℝ,
      x' ∈ ℤ^d ∧ r' ∈ Set.Ioo (0 : ℝ) 1 ∧ r' ≤ (1 : ℝ) / 2 ∧
        x' = AffineMap.lineMap p q r' := by
  by_cases hrhalf : r ≤ (1 : ℝ) / 2
  · exact ⟨x, r, hx, hr, hrhalf, hxline⟩
  · let x' : Fin d → ℝ := p + q - x
    let r' : ℝ := 1 - r
    have hr' : r' ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> dsimp [r'] <;> linarith [hr.1, hr.2]
    have hr'half : r' ≤ (1 : ℝ) / 2 := by
      dsimp [r']
      linarith
    have hx'int : x' ∈ ℤ^d := integerVectors_add_sub_mem hp hq hx
    have hx'line : x' = AffineMap.lineMap p q r' := by
      simp only [x']
      rw [hxline]
      ext k
      simp [r', AffineMap.lineMap_apply_module]
      ring
    exact ⟨x', r', hx'int, hr', hr'half, hx'line⟩

/-- Two distinct integral points
inside a segment with integral endpoints yield an integral point strictly before its midpoint. -/
lemma integralSegmentPoints_normalize_lt_half
    {d : ℕ} {p q x y : Fin d → ℝ} {r s : ℝ}
    (hp : p ∈ ℤ^d) (hq : q ∈ ℤ^d)
    (hx : x ∈ ℤ^d) (hy : y ∈ ℤ^d) (hxy : x ≠ y)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hxline : x = AffineMap.lineMap p q r)
    (hyline : y = AffineMap.lineMap p q s) :
    ∃ x' : Fin d → ℝ, ∃ r' : ℝ,
      x' ∈ ℤ^d ∧ r' ∈ Set.Ioo (0 : ℝ) ((1 : ℝ) / 2) ∧
        x' = AffineMap.lineMap p q r' := by
  have hpq : p ≠ q := by
    intro hpq
    rw [hpq] at hxline hyline
    simp at hxline hyline
    exact hxy (hxline.trans hyline.symm)
  by_cases hrlt : r < (1 : ℝ) / 2
  · exact ⟨x, r, hx, ⟨hr.1, hrlt⟩, hxline⟩
  by_cases hrgt : (1 : ℝ) / 2 < r
  · let x' : Fin d → ℝ := p + q - x
    let r' : ℝ := 1 - r
    have hr' : r' ∈ Set.Ioo (0 : ℝ) ((1 : ℝ) / 2) := by
      constructor <;> dsimp [r'] <;> linarith [hr.2]
    have hx'int : x' ∈ ℤ^d := integerVectors_add_sub_mem hp hq hx
    have hx'line : x' = AffineMap.lineMap p q r' := by
      simp only [x']
      rw [hxline]
      ext k
      simp [r', AffineMap.lineMap_apply_module]
      ring
    exact ⟨x', r', hx'int, hr', hx'line⟩
  have hrequal : r = (1 : ℝ) / 2 := by linarith
  have hsr : s ≠ r := by
    intro hsr
    apply hxy
    rw [hxline, hyline, hsr]
  by_cases hslt : s < (1 : ℝ) / 2
  · exact ⟨y, s, hy, ⟨hs.1, hslt⟩, hyline⟩
  have hsgt : (1 : ℝ) / 2 < s := by
    rcases lt_trichotomy s ((1 : ℝ) / 2) with h | h | h
    · exact (hslt h).elim
    · exact (hsr (h.trans hrequal.symm)).elim
    · exact h
  let y' : Fin d → ℝ := p + q - y
  let s' : ℝ := 1 - s
  have hs' : s' ∈ Set.Ioo (0 : ℝ) ((1 : ℝ) / 2) := by
    constructor <;> dsimp [s'] <;> linarith [hs.2]
  have hy'int : y' ∈ ℤ^d := integerVectors_add_sub_mem hp hq hy
  have hy'line : y' = AffineMap.lineMap p q s' := by
    simp only [y']
    rw [hyline]
    ext k
    simp [s', AffineMap.lineMap_apply_module]
    ring
  exact ⟨y', s', hy'int, hs', hy'line⟩

/-- An integral point strictly
inside a segment from an integral to a nonintegral endpoint can be dilated to lie beyond the
midpoint while remaining strictly inside and integral. -/
lemma integerSegmentPoint_normalize_gt_half
    {d : ℕ} {p q x : Fin d → ℝ} {r : ℝ}
    (hp : p ∈ ℤ^d) (hq : q ∉ ℤ^d) (hx : x ∈ ℤ^d)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hxline : x = AffineMap.lineMap p q r) :
    ∃ x' : Fin d → ℝ, ∃ r' : ℝ,
      x' ∈ ℤ^d ∧ r' ∈ Set.Ioo ((1 : ℝ) / 2) 1 ∧
        x' = AffineMap.lineMap p q r' := by
  rcases exists_nat_pow_near_of_lt_one hr.1 hr.2.le
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1) with
    ⟨n, hnlow, hnhigh⟩
  let r' : ℝ := (2 : ℝ) ^ n * r
  let x' : Fin d → ℝ := p + ((2 : ℕ) ^ n : ℝ) • (x - p)
  have hpow : (2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hpowSucc : (2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ (n + 1) = (1 : ℝ) / 2 := by
    calc
      (2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ (n + 1) =
          ((2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ n) * ((1 : ℝ) / 2) := by
            rw [pow_succ]
            ring
      _ = (1 : ℝ) / 2 := by rw [hpow]; norm_num
  have hpowpos : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hr'le : r' ≤ 1 := by
    dsimp [r']
    nlinarith
  have hr'gt : (1 : ℝ) / 2 < r' := by
    dsimp [r']
    nlinarith
  have hx'int : x' ∈ ℤ^d := by
    simpa [x'] using integerVectors_natDilation_mem hp hx ((2 : ℕ) ^ n)
  have hx'line : x' = AffineMap.lineMap p q r' := by
    simp only [x']
    rw [hxline]
    ext k
    simp [r', AffineMap.lineMap_apply_module]
    ring
  have hr'ne : r' ≠ 1 := by
    intro hr'one
    apply hq
    have hx'q : x' = q := by
      rw [hx'line, hr'one]
      simp
    rwa [← hx'q]
  have hr'lt : r' < 1 := lt_of_le_of_ne hr'le hr'ne
  exact ⟨x', r', hx'int, ⟨hr'gt, hr'lt⟩, hx'line⟩

/-- If a segment with integral endpoints has a unique lattice point in its relative interior,
its endpoint difference is twice an integer vector. -/
lemma exists_integerHalfEdge_of_unique_intrinsicInterior_integerPoint
    {d : ℕ} {p q : Fin d → ℝ}
    (hp : p ∈ ℤ^d)
    (hq : q ∈ ℤ^d)
    (hseg : ∃! x : Fin d → ℝ, x ∈ intrinsicInterior ℝ (segment ℝ p q) ∧ x ∈ ℤ^d) :
    ∃ u : Fin d → ℤ, q - p = fun i ↦ (2 : ℝ) * (u i : ℝ) := by
  classical
  rcases hseg with ⟨x, hx, huniq⟩
  let m : (Fin d → ℝ) := midpoint ℝ p q
  let σ : (Fin d → ℝ) ≃ᵃⁱ[ℝ] (Fin d → ℝ) := AffineIsometryEquiv.pointReflection ℝ m
  have hσseg : σ '' segment ℝ p q = segment ℝ p q := by
    -- Reflection in the segment midpoint swaps the endpoints and preserves the whole segment.
    calc
      σ '' segment ℝ p q = segment ℝ (σ p) (σ q) := by
        exact image_segment ℝ σ.toAffineMap p q
      _ = segment ℝ q p := by
        simp [σ, m]
      _ = segment ℝ p q := by
        rw [segment_symm]
  have hσx_mem :
      σ x ∈ intrinsicInterior ℝ (segment ℝ p q) := by
    -- Intrinsic interior is preserved by the midpoint reflection, so the reflected witness is
    -- still an intrinsic-interior point of the same segment.
    have himage :
        σ x ∈ intrinsicInterior ℝ (σ.toAffineIsometry '' segment ℝ p q) := by
      rw [AffineIsometry.intrinsicInterior_image (φ := σ.toAffineIsometry)
        (s := segment ℝ p q)]
      exact ⟨x, hx.1, rfl⟩
    simpa [hσseg] using himage
  have hσx_int : σ x ∈ ℤ^d := by
    have hreflect : σ x = p + q - x := by
      funext i
      simp [σ, m, AffineIsometryEquiv.pointReflection_apply, midpoint,
        AffineMap.lineMap_apply_module]
      ring
    rw [hreflect]
    exact integerVectors_add_sub_mem hp hq hx.2
  have hfix : σ x = x := huniq (σ x) ⟨hσx_mem, hσx_int⟩
  have hxmid : x = m := by
    simpa [σ, m] using
      (AffineIsometryEquiv.pointReflection_fixed_iff (𝕜 := ℝ) (x := m) (y := x)).mp hfix
  have hm_int : m ∈ ℤ^d := by
    simpa [hxmid] using hx.2
  rcases (mem_integerVectors_iff).1 hp with ⟨zp, hp_eq⟩
  rcases (mem_integerVectors_iff).1 hm_int with ⟨zm, hm_eq⟩
  refine ⟨fun i ↦ zm i - zp i, ?_⟩
  -- Rewriting the midpoint equation coordinatewise exposes the desired doubled half-edge.
  funext i
  have hm_coord : (m i) = (zm i : ℝ) := by
    simpa [hm_eq] using congrFun hm_eq i
  have hp_coord : p i = (zp i : ℝ) := by
    simpa [hp_eq] using congrFun hp_eq i
  have hmid_coord : m i = (p i + q i) / 2 := by
    simp [m, midpoint, AffineMap.lineMap_apply_module]
    ring
  calc
    q i - p i = (2 : ℝ) * ((zm i : ℝ) - (zp i : ℝ)) := by
      linarith [hm_coord, hp_coord, hmid_coord]
    _ = (2 : ℝ) * ((zm i - zp i : ℤ) : ℝ) := by
      rw [Int.cast_sub]
