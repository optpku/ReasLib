/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Local convexity at a junction of affine pieces

A real function is locally convex at a point if it is convex on some convex
neighborhood of the point. When two affine pieces meet there, local convexity
holds if the left slope is at most the right slope, while a strict drop rules it
out. The module also recovers the side slopes from agreement with affine formulas
on open intervals.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 6.5.
-/

@[expose] public section

/-- `LocallyConvexAt π x` means that `π` is convex on some convex neighborhood of `x`. -/
def LocallyConvexAt (π : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ s : Set ℝ, s ∈ nhds x ∧ Convex ℝ s ∧ ConvexOn ℝ s π

/-- Local convexity at `x` is equivalent to convexity on some convex neighborhood of `x`. -/
theorem locallyConvexAt_iff {π : ℝ → ℝ} {x : ℝ} :
    LocallyConvexAt π x ↔
      ∃ s : Set ℝ, s ∈ nhds x ∧ Convex ℝ s ∧ ConvexOn ℝ s π :=
  Iff.rfl

/-- Every real affine function is convex on every convex real domain. -/
private theorem convexOn_affineReal
    {s : Set ℝ} (hs : Convex ℝ s) (m b : ℝ) :
    ConvexOn ℝ s (fun x : ℝ ↦ m * x + b) := by
  -- Affine real maps are linear maps plus constants, so the standard convexity owners apply.
  have hlinear :
      ConvexOn ℝ s (fun x : ℝ ↦ m * x) := by
    simpa [LinearMap.smulRight_apply, mul_comm] using
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight m).convexOn hs
  exact hlinear.add_const b

/-- Affine behavior on a convex neighborhood gives local convexity. -/
theorem locallyConvexAt_of_affineNeighborhood
    {π : ℝ → ℝ} {x : ℝ} {s : Set ℝ}
    (hs_nhds : s ∈ nhds x) (hs_convex : Convex ℝ s)
    {m b : ℝ} (hEq : Set.EqOn π (fun y ↦ m * y + b) s) :
    LocallyConvexAt π x := by
  -- Rewrite the local function values to the affine model and use exact convexity of that model.
  refine ⟨s, hs_nhds, hs_convex, ?_⟩
  exact (convexOn_affineReal hs_convex m b).congr fun y hy ↦ (hEq hy).symm

/-- A function has affine sides at `x` with specified left and right slopes when it agrees with
the corresponding formulas anchored at `g x` on closed intervals immediately to either side of
`x`. -/
def HasAffineSidesAt (g : ℝ → ℝ) (x mLeft mRight : ℝ) : Prop :=
  ∃ u v : ℝ, u < x ∧ x < v ∧
    Set.EqOn g (fun y ↦ g x + mLeft * (y - x)) (Set.Icc u x) ∧
      Set.EqOn g (fun y ↦ g x + mRight * (y - x)) (Set.Icc x v)

/-- Ordered affine side slopes make a function convex on a neighborhood of their common anchor. -/
lemma HasAffineSidesAt.locallyConvexAt
    {g : ℝ → ℝ} {x mLeft mRight : ℝ}
    (hsides : HasAffineSidesAt g x mLeft mRight)
    (hslopes : mLeft ≤ mRight) :
    LocallyConvexAt g x := by
  rcases hsides with ⟨u, v, hu, hv, hleft, hright⟩
  have hdomain : Convex ℝ (Set.Icc u v) := convex_Icc _ _
  have hleft_convex :
      ConvexOn ℝ (Set.Icc u v) (fun y ↦ g x + mLeft * (y - x)) := by
    have hfun :
        (fun y : ℝ ↦ g x + mLeft * (y - x)) =
          fun y ↦ mLeft * y + (g x - mLeft * x) := by
      funext y
      ring
    rw [hfun]
    exact convexOn_affineReal hdomain mLeft (g x - mLeft * x)
  have hright_convex :
      ConvexOn ℝ (Set.Icc u v) (fun y ↦ g x + mRight * (y - x)) := by
    have hfun :
        (fun y : ℝ ↦ g x + mRight * (y - x)) =
          fun y ↦ mRight * y + (g x - mRight * x) := by
      funext y
      ring
    rw [hfun]
    exact convexOn_affineReal hdomain mRight (g x - mRight * x)
  have hsup := hleft_convex.sup hright_convex
  refine ⟨Set.Icc u v, ?_, hdomain, ?_⟩
  · -- The strict side endpoints put the closed interval in the neighborhood filter of `x`.
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hu, hv⟩) ?_
    intro y hy
    exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  · refine hsup.congr fun y hy ↦ ?_
    change max (g x + mLeft * (y - x)) (g x + mRight * (y - x)) = g y
    by_cases hyx : y ≤ x
    · calc
        max (g x + mLeft * (y - x)) (g x + mRight * (y - x)) =
            g x + mLeft * (y - x) := by
              rw [max_eq_left]
              nlinarith
        _ = g y := (hleft ⟨hy.1, hyx⟩).symm
    · have hxy : x ≤ y := le_of_not_ge hyx
      calc
        max (g x + mLeft * (y - x)) (g x + mRight * (y - x)) =
            g x + mRight * (y - x) := by
              rw [max_eq_right]
              nlinarith
        _ = g y := (hright ⟨hxy, hy.2⟩).symm

/-- If an affine neighborhood overlaps both affine sides, then the two recorded side slopes
coincide. -/
lemma HasAffineSidesAt.slopes_eq_of_eqOn_openInterval
    {g : ℝ → ℝ} {x mLeft mRight a b m c : ℝ}
    (hsides : HasAffineSidesAt g x mLeft mRight)
    (ha : a < x) (hb : x < b)
    (hEq : Set.EqOn g (fun y ↦ m * y + c) (Set.Ioo a b)) :
    mLeft = mRight := by
  rcases hsides with ⟨u, v, hu, hv, hleft, hright⟩
  let yLeft : ℝ := (max u a + x) / 2
  have hmax_left : max u a < x := max_lt hu ha
  have hyLeft_lt : yLeft < x := by
    dsimp [yLeft]
    linarith
  have hyLeft_side : yLeft ∈ Set.Icc u x := by
    constructor
    · dsimp [yLeft]
      linarith [le_max_left u a]
    · exact hyLeft_lt.le
  have hyLeft_affine : yLeft ∈ Set.Ioo a b := by
    constructor
    · dsimp [yLeft]
      linarith [le_max_right u a]
    · exact hyLeft_lt.trans hb
  have hx_affine : x ∈ Set.Ioo a b := ⟨ha, hb⟩
  have hleft_product : (mLeft - m) * (yLeft - x) = 0 := by
    have hside := hleft hyLeft_side
    have hmodel_y := hEq hyLeft_affine
    have hmodel_x := hEq hx_affine
    nlinarith
  have hleft_slope : mLeft = m := by
    have hdiff : yLeft - x ≠ 0 := sub_ne_zero.mpr (ne_of_lt hyLeft_lt)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hleft_product).resolve_right hdiff)
  let yRight : ℝ := (x + min v b) / 2
  have hright_min : x < min v b := lt_min hv hb
  have hx_lt_yRight : x < yRight := by
    dsimp [yRight]
    linarith
  have hyRight_side : yRight ∈ Set.Icc x v := by
    constructor
    · exact hx_lt_yRight.le
    · dsimp [yRight]
      linarith [min_le_left v b]
  have hyRight_affine : yRight ∈ Set.Ioo a b := by
    constructor
    · exact ha.trans hx_lt_yRight
    · dsimp [yRight]
      linarith [min_le_right v b]
  have hright_product : (mRight - m) * (yRight - x) = 0 := by
    have hside := hright hyRight_side
    have hmodel_y := hEq hyRight_affine
    have hmodel_x := hEq hx_affine
    nlinarith
  have hright_slope : mRight = m := by
    have hdiff : yRight - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx_lt_yRight)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hright_product).resolve_right hdiff)
  exact hleft_slope.trans hright_slope.symm

/-- A strict downward jump between
two adjacent affine slopes prevents local convexity at their common endpoint. -/
theorem notLocallyConvexAt_of_affineSlopeDrop
    {g : ℝ → ℝ} {a x b mLeft mRight cLeft cRight : ℝ}
    (hax : a < x) (hxb : x < b)
    (hleft : Set.EqOn g (fun r ↦ mLeft * r + cLeft) (Set.Icc a x))
    (hright : Set.EqOn g (fun r ↦ mRight * r + cRight) (Set.Icc x b))
    (hdrop : mRight < mLeft) :
    ¬ LocallyConvexAt g x := by
  intro hlocal
  rcases hlocal with ⟨s, hs_nhds, _hs_convex, hs⟩
  rcases Metric.mem_nhds_iff.mp hs_nhds with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) (min ((x - a) / 2) ((b - x) / 2))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ_le_ε : δ < ε := by
    have hle : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hδ_le_left : δ ≤ (x - a) / 2 := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_right : δ ≤ (b - x) / 2 := by
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hleft_mem : x - δ ∈ s := by
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq]
    rw [show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ]
    exact hδ_le_ε
  have hright_mem : x + δ ∈ s := by
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq]
    rw [show x + δ - x = δ by ring, abs_of_pos hδ]
    exact hδ_le_ε
  have hleft_cell : x - δ ∈ Set.Icc a x := by
    constructor <;> linarith
  have hx_left : x ∈ Set.Icc a x := ⟨hax.le, le_rfl⟩
  have hx_right : x ∈ Set.Icc x b := ⟨le_rfl, hxb.le⟩
  have hright_cell : x + δ ∈ Set.Icc x b := by
    constructor <;> linarith
  have hmeet : mLeft * x + cLeft = mRight * x + cRight := by
    calc
      mLeft * x + cLeft = g x := (hleft hx_left).symm
      _ = mRight * x + cRight := hright hx_right
  have hleft_lt : x - δ < x := by linarith
  have hright_lt : x < x + δ := by linarith
  have hmono :=
    hs.slope_mono_adjacent (y := x) hleft_mem hright_mem hleft_lt hright_lt
  rw [hleft hleft_cell, hleft hx_left, hright hright_cell] at hmono
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hslope_left :
      (mLeft * x + cLeft - (mLeft * (x - δ) + cLeft)) / (x - (x - δ)) =
        mLeft := by
    field_simp [hδ_ne]
    ring
  have hslope_right :
      (mRight * (x + δ) + cRight - (mLeft * x + cLeft)) / (x + δ - x) =
        mRight := by
    rw [hmeet]
    field_simp [hδ_ne]
    ring
  rw [hslope_left, hslope_right] at hmono
  exact (not_le_of_gt hdrop hmono).elim
