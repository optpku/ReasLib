/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import ReasLib.Dynamics.Ergodic.AddCircleRotation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval equidistribution for irrational rotations

For irrational `α` and a nonempty proper half-open subinterval `[a, b)` of
`[0, 1)`, the proportion of indices `1 ≤ i ≤ n` with fractional part of
`i * α` in the interval tends to `b - a`. The proof bounds the interval
indicator above and below by continuous functions on the unit additive circle
and applies convergence of their orbit averages.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Filter MeasureTheory Metric
open scoped Topology

namespace UnitAddCircle

/-- The Birkhoff average of an indicator is the corresponding
cardinality ratio of visit times. -/
private theorem birkhoffAverage_indicator_eq_card_div {α : ℝ} {s : Set UnitAddCircle} (n : ℕ)
    (x : UnitAddCircle) :
    birkhoffAverage ℝ (fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))
        (Set.indicator s (fun _ ↦ (1 : ℝ))) n x =
      ((@Finset.filter ℕ (fun i ↦ ((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x ∈ s)
        (Classical.decPred _) (Finset.range n)).card : ℝ) / n := by
  classical
  let times : Set ℕ :=
    {i : ℕ | i < n ∧ ((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x ∈ s}
  let timesFin : times.Finite := (Set.finite_lt_nat n).subset fun _ hi ↦ hi.1
  have htimes :
      timesFin.toFinset =
        (Finset.range n).filter
          (fun i ↦ ((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x ∈ s) := by
    ext i
    simp [times]
  have hsum :
      ∑ i ∈ Finset.range n,
          Set.indicator s (fun _ ↦ (1 : ℝ))
            (((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x) =
        (times.ncard : ℝ) := by
    calc
      ∑ i ∈ Finset.range n,
          Set.indicator s (fun _ ↦ (1 : ℝ))
            (((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x) =
          (((Finset.range n).filter
              (fun i ↦
                ((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x ∈ s)).card : ℝ) := by
            simpa only [Set.indicator_apply] using
              (Finset.sum_boole
                (fun i ↦ ((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x ∈ s)
                (Finset.range n) :
                (∑ i ∈ Finset.range n,
                    if ((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x ∈ s then
                      (1 : ℝ)
                    else 0) =
                  (((Finset.range n).filter
                      (fun i ↦
                        ((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x ∈ s)).card :
                    ℝ))
      _ = (times.ncard : ℝ) := by
            rw [Set.ncard_eq_toFinset_card times timesFin, htimes]
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul]
  calc
    (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n,
          Set.indicator s (fun _ ↦ (1 : ℝ))
            (((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x) =
        (n : ℝ)⁻¹ * (times.ncard : ℝ) := by
          rw [hsum]
    _ = (times.ncard : ℝ) / n := by
          rw [div_eq_mul_inv, mul_comm]
    _ = (((Finset.range n).filter (fun i ↦
          ((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x ∈ s)).card : ℝ) / n := by
          congr 1
          rw [Set.ncard_eq_toFinset_card times timesFin, htimes]

/-- Changing from the standard `Int.fract` chart to an `equivIoc`
chart away from the seam does not change membership in the interval. -/
private theorem fract_mem_Ico_iff_equivIoc_mem_Ico {a b c y : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc_lt_a : c < a) (hb_le : b ≤ c + 1) :
    Int.fract y ∈ Set.Ico a b ↔
      ((AddCircle.equivIoc (1 : ℝ) c) (y : UnitAddCircle)).1 ∈ Set.Ico a b := by
  have h0 : toIcoMod (show (0 : ℝ) < 1 by norm_num) 0 y = Int.fract y := by
    simpa using (toIcoMod_eq_fract_mul (hp := show (0 : ℝ) < 1 by norm_num) y)
  have hc :
      ((AddCircle.equivIoc (1 : ℝ) c) (y : UnitAddCircle)).1 =
        toIocMod (show (0 : ℝ) < 1 by norm_num) c y := by
    simp [AddCircle.equivIoc, QuotientAddGroup.equivIocMod_coe]
  constructor
  · intro hy
    rw [hc]
    have hy' : toIcoMod (show (0 : ℝ) < 1 by norm_num) 0 y ∈ Set.Ioc c (c + 1) := by
      rw [h0]
      exact ⟨lt_of_lt_of_le hc_lt_a hy.1, lt_of_lt_of_le hy.2 hb_le |>.le⟩
    have hEq :
        toIocMod (show (0 : ℝ) < 1 by norm_num) c y =
          toIcoMod (show (0 : ℝ) < 1 by norm_num) 0 y := by
      rw [← toIocMod_toIcoMod (hp := show (0 : ℝ) < 1 by norm_num) c 0 y]
      exact (toIocMod_eq_self (hp := show (0 : ℝ) < 1 by norm_num)).2 hy'
    simpa [h0, hEq] using hy
  · intro hy
    rw [hc] at hy
    have hy' : toIocMod (show (0 : ℝ) < 1 by norm_num) c y ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      exact ⟨ha.trans hy.1, lt_of_lt_of_le hy.2 (by simpa using hb)⟩
    have hEq :
        toIcoMod (show (0 : ℝ) < 1 by norm_num) 0 y =
          toIocMod (show (0 : ℝ) < 1 by norm_num) c y := by
      rw [← toIcoMod_toIocMod (hp := show (0 : ℝ) < 1 by norm_num) 0 c y]
      exact (toIcoMod_eq_self (hp := show (0 : ℝ) < 1 by norm_num)).2 hy'
    have hEq' : Int.fract y = toIocMod (show (0 : ℝ) < 1 by norm_num) c y := by
      simpa [h0] using hEq
    simpa [hEq'] using hy

/-- Evaluating a lifted thickened indicator in the `equivIoc`
chart is the same as evaluating the original thickened indicator on the chart coordinate. -/
private theorem liftIoc_thickenedIndicator_apply {δ : ℝ} (hδ : 0 < δ) {E : Set ℝ} {c : ℝ}
    (z : UnitAddCircle) :
    AddCircle.liftIoc (1 : ℝ) c (fun x ↦ ((thickenedIndicator hδ E x : ℝ))) z =
      (thickenedIndicator hδ E (((AddCircle.equivIoc (1 : ℝ) c) z).1) : ℝ) := by
  -- Proof comment: move `z` to its preferred representative in `Set.Ioc c (c + 1)` and then
  -- apply the defining computation rule of `liftIoc`.
  rfl

/-- If `δ` is at most the distance from `c` to the left endpoint,
then `c` does not belong to the `δ`-thickening of `Set.Icc a b`. -/
private theorem leftEndpoint_notMem_thickening_Icc {a b c δ : ℝ}
    (hc_lt_a : c < a) (hδ_le : δ ≤ a - c) :
    c ∉ thickening δ (Set.Icc a b) := by
  -- Proof comment: every point of `Set.Icc a b` lies at distance at least `a - c` from `c`.
  rw [mem_thickening_iff]
  intro hmem
  rcases hmem with ⟨z, hz, hdist⟩
  have hz_gt : c < z := lt_of_lt_of_le hc_lt_a hz.1
  have hdist' : |c - z| < δ := by
    simpa [Real.dist_eq] using hdist
  have habs : |c - z| = z - c := by
    rw [abs_of_neg (sub_neg.mpr hz_gt)]
    ring
  have hgap : δ ≤ z - c := by
    linarith [hz.1, hδ_le]
  have hlt : z - c < δ := by
    linarith [habs, hdist']
  exact (not_lt_of_ge hgap) hlt

/-- If `δ` is at most the distance from the right endpoint to `c + 1`,
then `c + 1` does not belong to the `δ`-thickening of `Set.Icc a b`. -/
private theorem rightEndpoint_notMem_thickening_Icc {a b c δ : ℝ}
    (hb_lt : b < c + 1) (hδ_le : δ ≤ c + 1 - b) :
    c + 1 ∉ thickening δ (Set.Icc a b) := by
  -- Proof comment: every point of `Set.Icc a b` lies at distance at least `c + 1 - b` from `c + 1`.
  rw [mem_thickening_iff]
  intro hmem
  rcases hmem with ⟨z, hz, hdist⟩
  have hz_lt : z < c + 1 := lt_of_le_of_lt hz.2 hb_lt
  have hdist' : |z - (c + 1)| < δ := by
    simpa [Real.dist_eq, abs_sub_comm] using hdist
  have habs : |z - (c + 1)| = c + 1 - z := by
    rw [abs_of_neg (sub_neg.mpr hz_lt)]
    ring
  have hgap : δ ≤ c + 1 - z := by
    linarith [hz.2, hδ_le]
  have hlt : c + 1 - z < δ := by
    linarith [habs, hdist']
  exact (not_lt_of_ge hgap) hlt

/-- A lifted thickened indicator is continuous once the chart seam
misses the corresponding thickening. -/
private theorem continuous_liftIoc_thickenedIndicator {δ c : ℝ} (hδ : 0 < δ) {E : Set ℝ}
    (hc_out : c ∉ thickening δ E) (hc1_out : c + 1 ∉ thickening δ E) :
    Continuous (AddCircle.liftIoc (1 : ℝ) c (fun x ↦ ((thickenedIndicator hδ E x : ℝ)))) := by
  -- Proof comment: `liftIoc_continuous` reduces continuity to matching boundary values and
  -- continuity on the chart interval; both seam values are zero off the thickening.
  refine AddCircle.liftIoc_continuous ?_ ?_
  · simp [thickenedIndicator_zero hδ E hc_out, thickenedIndicator_zero hδ E hc1_out]
  · exact (NNReal.continuous_coe.comp (thickenedIndicator hδ E).continuous).continuousOn

/-- If a point lies outside `Set.Ico a b`, then it also lies outside
the `δ`-thickening of the shrunken interval `Set.Icc (a + δ) (b - δ)`. -/
private theorem notMem_thickening_innerIcc_of_not_mem_Ico {a b δ x : ℝ}
    (hδ : 0 < δ) (hx : x ∉ Set.Ico a b) :
    x ∉ thickening δ (Set.Icc (a + δ) (b - δ)) := by
  -- Proof comment: a witness in the shrunken interval would force `x` to be at least `δ` away
  -- from that witness on whichever side of `Set.Ico a b` it lies.
  rw [mem_thickening_iff]
  intro hmem
  rcases hmem with ⟨z, hz, hdist⟩
  rcases lt_or_ge x a with hxa | hax
  · have hdist' : |x - z| < δ := by
      simpa [Real.dist_eq] using hdist
    have hgap : δ ≤ z - x := by
      linarith [hz.1]
    have hlt : z - x < δ := by
      have habs : |x - z| = z - x := by
        rw [abs_of_neg]
        · ring
        · have : x < z := by linarith [hz.1, hδ]
          linarith
      linarith [habs, hdist']
    exact (not_lt_of_ge hgap) hlt
  · have hbx : b ≤ x := by
      by_contra hbx
      exact hx ⟨hax, lt_of_not_ge hbx⟩
    have hdist' : |z - x| < δ := by
      simpa [Real.dist_eq, abs_sub_comm] using hdist
    have hgap : δ ≤ x - z := by
      linarith [hz.2, hbx]
    have hlt : x - z < δ := by
      have habs : |z - x| = x - z := by
        rw [abs_of_neg]
        · ring
        · have : z < x := by linarith [hz.2, hδ, hbx]
          linarith
      linarith [habs, hdist']
    exact (not_lt_of_ge hgap) hlt

/-- The indicator of a half-open interval in a circle chart is one exactly when the
chart coordinate belongs to the interval, and is zero elsewhere. -/
private theorem chartIcoIndicator_apply {a b c : ℝ} (z : UnitAddCircle) :
    Set.indicator {u : UnitAddCircle | ((AddCircle.equivIoc (1 : ℝ) c) u).1 ∈ Set.Ico a b}
        (fun _ ↦ (1 : ℝ)) z =
      if ((AddCircle.equivIoc (1 : ℝ) c) z).1 ∈ Set.Ico a b then 1 else 0 := by
  -- Proof comment: the charted indicator is just an `if` on membership of the chart coordinate.
  let s : Set UnitAddCircle := {u : UnitAddCircle | ((AddCircle.equivIoc (1 : ℝ) c) u).1 ∈ Set.Ico a b}
  by_cases hz : z ∈ s
  · rw [Set.indicator_of_mem hz]
    exact (ite_eq_left hz).symm
  · rw [Set.indicator_of_notMem hz]
    exact (ite_eq_right hz).symm

/-- For a positive radius, the lifted thickened indicator of the closed interval
dominates the chart indicator of the corresponding half-open interval. -/
private theorem indicator_le_liftIoc_thickenedIndicator_Icc {a b c δ : ℝ} (hδ : 0 < δ)
    (z : UnitAddCircle) :
    Set.indicator {u : UnitAddCircle | ((AddCircle.equivIoc (1 : ℝ) c) u).1 ∈ Set.Ico a b}
        (fun _ ↦ (1 : ℝ)) z
      ≤ AddCircle.liftIoc (1 : ℝ) c
          (fun x ↦ ((thickenedIndicator hδ (Set.Icc a b) x : ℝ))) z := by
  -- Proof comment: on the interval itself the outer envelope equals `1`, and off the interval the
  -- indicator already vanishes.
  by_cases hz : ((AddCircle.equivIoc (1 : ℝ) c) z).1 ∈ Set.Ico a b
  · have hone :
        AddCircle.liftIoc (1 : ℝ) c
            (fun x ↦ ((thickenedIndicator hδ (Set.Icc a b) x : ℝ))) z = 1 := by
        rw [liftIoc_thickenedIndicator_apply (c := c) hδ z]
        exact_mod_cast thickenedIndicator_one hδ (Set.Icc a b) ⟨hz.1, hz.2.le⟩
    rw [chartIcoIndicator_apply, ite_eq_left hz]
    simpa [hone] using hone.ge
  · have hnonneg :
        0 ≤ AddCircle.liftIoc (1 : ℝ) c
          (fun x ↦ ((thickenedIndicator hδ (Set.Icc a b) x : ℝ))) z := by
      rw [liftIoc_thickenedIndicator_apply (c := c) hδ z]
      positivity
    rw [chartIcoIndicator_apply, ite_eq_right hz]
    simpa using hnonneg

/-- The lifted inner thickened indicator is pointwise bounded above by
the exact interval indicator on the chart. -/
private theorem liftIoc_thickenedIndicator_innerIcc_le_indicator {a b c δ : ℝ} (hδ : 0 < δ)
    (z : UnitAddCircle) :
    AddCircle.liftIoc (1 : ℝ) c
        (fun x ↦ ((thickenedIndicator hδ (Set.Icc (a + δ) (b - δ)) x : ℝ))) z
      ≤ Set.indicator {u : UnitAddCircle | ((AddCircle.equivIoc (1 : ℝ) c) u).1 ∈ Set.Ico a b}
          (fun _ ↦ (1 : ℝ)) z := by
  -- Proof comment: outside the interval the inner envelope vanishes because its support stays
  -- at least `δ` away from the boundary, while inside the interval it is bounded by `1`.
  by_cases hz : ((AddCircle.equivIoc (1 : ℝ) c) z).1 ∈ Set.Ico a b
  · have hle :
        AddCircle.liftIoc (1 : ℝ) c
            (fun x ↦ ((thickenedIndicator hδ (Set.Icc (a + δ) (b - δ)) x : ℝ))) z ≤ 1 := by
        rw [liftIoc_thickenedIndicator_apply (c := c) hδ z]
        exact_mod_cast thickenedIndicator_le_one hδ (Set.Icc (a + δ) (b - δ)) _
    rw [chartIcoIndicator_apply, ite_eq_left hz]
    simpa using hle
  · have hzero :
        AddCircle.liftIoc (1 : ℝ) c
            (fun x ↦ ((thickenedIndicator hδ (Set.Icc (a + δ) (b - δ)) x : ℝ))) z = 0 := by
        rw [liftIoc_thickenedIndicator_apply (c := c) hδ z]
        exact_mod_cast
          thickenedIndicator_zero hδ (Set.Icc (a + δ) (b - δ))
            (notMem_thickening_innerIcc_of_not_mem_Ico (a := a) (b := b) hδ hz)
    rw [chartIcoIndicator_apply, ite_eq_right hz]
    simpa [hzero] using hzero.le

/-- Shrinking radii tending to `0` gives interval integrals of
thickened indicators converging to the interval length on a seam-free chart. -/
private theorem tendsto_intervalIntegral_thickenedIndicator_Icc
    {a b c : ℝ} {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k)
    (hδ_tendsto : Tendsto δ atTop (𝓝 0)) (hc_lt_a : c < a) (hab : a < b) (hb_lt : b < c + 1) :
    Tendsto
      (fun k : ℕ ↦
        ∫ x in c..c + 1, ((thickenedIndicator (hδ_pos k) (Set.Icc a b) x : ℝ)))
      atTop
      (𝓝 (b - a)) := by
  -- Proof comment: the closed interval already sits inside `Set.Ioc c (c + 1)`, so the general
  -- thickened-indicator convergence theorem reduces immediately to the interval length.
  let F : Set ℝ := Set.Icc a b
  have hF_closed : IsClosed F := isClosed_Icc
  have hT :=
    tendsto_integral_thickenedIndicator_of_isClosed
      (μ := volume.restrict (Set.Ioc c (c + 1))) hF_closed hδ_pos hδ_tendsto
  have hMeas : MeasurableSet F := hF_closed.measurableSet
  have hsub : F ⊆ Set.Ioc c (c + 1) := by
    intro x hx
    exact ⟨lt_of_lt_of_le hc_lt_a hx.1, (lt_of_le_of_lt hx.2 hb_lt).le⟩
  have hMeasure :
      (volume.restrict (Set.Ioc c (c + 1))).real F = b - a := by
    rw [Measure.real_def, Measure.restrict_apply hMeas, Set.inter_eq_left.mpr hsub,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hcc : c ≤ c + 1 := by linarith
  simpa [F, intervalIntegral.integral_of_le hcc, hMeasure] using hT

/-- For a positive radius `δ`, a nonempty inner interval `[a + δ, b - δ]`, and
`[a, b]` strictly inside the chart, the integral of the lifted inner thickened indicator
is at least `b - a - 2 * δ`. -/
private theorem le_integral_liftIoc_thickenedIndicator_innerIcc {a b c δ : ℝ} (hδ : 0 < δ)
    (hc_lt_a : c < a) (hb_lt : b < c + 1) (hinner : a + δ ≤ b - δ) :
    b - a - 2 * δ ≤
      ∫ x : UnitAddCircle,
        AddCircle.liftIoc (1 : ℝ) c
          (fun x ↦ ((thickenedIndicator hδ (Set.Icc (a + δ) (b - δ)) x : ℝ))) x
          ∂(volume : Measure UnitAddCircle) := by
  -- Proof comment: the inner interval lies inside the chart interval, and the thickened indicator
  -- dominates the exact indicator of that inner interval.
  let Finner : Set ℝ := Set.Icc (a + δ) (b - δ)
  have hFinner_closed : IsClosed Finner := isClosed_Icc
  have hFinner_sub : Finner ⊆ Set.Ioc c (c + 1) := by
    intro x hx
    constructor
    · have hcx : c < x := by
        have hax : a < x := by linarith [hx.1, hδ]
        exact lt_trans hc_lt_a hax
      exact hcx
    · have hxb : x < b := by linarith [hx.2, hδ]
      exact (lt_trans hxb hb_lt).le
  have hRestrict :
      b - a - 2 * δ ≤
        ∫ x, ((thickenedIndicator hδ Finner x : ℝ)) ∂(volume.restrict (Set.Ioc c (c + 1))) := by
    calc
      b - a - 2 * δ = volume.real Finner := by
        rw [show Finner = Set.Icc (a + δ) (b - δ) by rfl, Real.volume_real_Icc_of_le hinner]
        ring
      _ = (volume.restrict (Set.Ioc c (c + 1))).real Finner := by
        simp [Finner, Measure.real_def, Measure.restrict_apply hFinner_closed.measurableSet,
          Set.inter_eq_left.mpr hFinner_sub]
      _ = ∫ x, (Finner.indicator (fun _ ↦ (1 : ℝ))) x ∂(volume.restrict (Set.Ioc c (c + 1))) := by
        symm
        exact integral_indicator_one hFinner_closed.measurableSet
      _ ≤ ∫ x, ((thickenedIndicator hδ Finner x : ℝ)) ∂(volume.restrict (Set.Ioc c (c + 1))) := by
        refine integral_mono ?_ (integrable_thickenedIndicator _ _) ?_
        · exact
            (integrable_indicator_iff hFinner_closed.measurableSet).mpr
              (integrable_const _).integrableOn
        · intro x
          by_cases hx : x ∈ Finner
          · have hone : thickenedIndicator hδ Finner x = 1 :=
              thickenedIndicator_one hδ Finner hx
            norm_num [hx, hone]
          · have hzero : Finner.indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
              simp [hx]
            have hnonneg : 0 ≤ (thickenedIndicator hδ Finner x : ℝ) := by
              positivity
            simpa [hzero] using hnonneg
  have hcc : c ≤ c + 1 := by linarith
  have hLift :
      ∫ x : UnitAddCircle,
          AddCircle.liftIoc (1 : ℝ) c
            (fun x ↦ ((thickenedIndicator hδ Finner x : ℝ))) x ∂(volume : Measure UnitAddCircle) =
        ∫ x in c..c + 1, ((thickenedIndicator hδ Finner x : ℝ)) := by
    simpa [Finner] using
      (AddCircle.integral_liftIoc_eq_intervalIntegral
        (T := (1 : ℝ)) (t := c)
        (f := fun x ↦ ((thickenedIndicator hδ Finner x : ℝ))))
  calc
    b - a - 2 * δ ≤
        ∫ x, ((thickenedIndicator hδ Finner x : ℝ)) ∂(volume.restrict (Set.Ioc c (c + 1))) :=
      hRestrict
    _ = ∫ x in c..c + 1, ((thickenedIndicator hδ Finner x : ℝ)) := by
      simp [intervalIntegral.integral_of_le hcc]
    _ = ∫ x : UnitAddCircle,
          AddCircle.liftIoc (1 : ℝ) c
            (fun x ↦ ((thickenedIndicator hδ Finner x : ℝ))) x ∂(volume : Measure UnitAddCircle) := by
      simpa [Finner] using hLift.symm

/-- The positive-time irrational orbit visits an interval in a seam-free
chart with asymptotic frequency equal to its length. -/
private theorem tendsto_chart_Ico_frequency {α a b c : ℝ}
    (hα : Irrational α) (ha : 0 ≤ a) (hab : a < b) (hc_lt_a : c < a) (hb_lt : b < c + 1) :
    Tendsto
      (fun n : ℕ ↦
        (((Finset.range n).filter (fun i : ℕ ↦
            ((AddCircle.equivIoc (1 : ℝ) c) ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle)).1 ∈
              Set.Ico a b)).card : ℝ) / n)
      atTop
      (𝓝 (b - a)) := by
  classical
  let τ : UnitAddCircle → UnitAddCircle := fun y ↦ y + (α : UnitAddCircle)
  let x₀ : UnitAddCircle := (α : UnitAddCircle)
  let margin : ℝ := min (a - c) (c + 1 - b)
  have hmargin_pos : 0 < margin := by
    refine lt_min ?_ ?_
    · linarith
    · linarith
  let δ : ℕ → ℝ := fun k ↦ margin / (k + 2)
  have hδ_pos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have hδ_lt_margin : ∀ k, δ k < margin := by
    intro k
    dsimp [δ]
    have hk : 0 < (k : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hk]
    nlinarith
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    convert ((tendsto_const_div_atTop_nhds_zero_nat margin).comp (tendsto_add_atTop_nat 2)) using 1
    ext n
    simp [δ]
  have hUpperInt :
      Tendsto
        (fun k : ℕ ↦
          ∫ x in c..c + 1, ((thickenedIndicator (hδ_pos k) (Set.Icc a b) x : ℝ)))
        atTop
        (𝓝 (b - a)) := by
    exact tendsto_intervalIntegral_thickenedIndicator_Icc
      hδ_pos hδ_tendsto hc_lt_a hab hb_lt
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  have hUpperEvent :
      ∀ᶠ k : ℕ in atTop,
        ∫ x in c..c + 1, ((thickenedIndicator (hδ_pos k) (Set.Icc a b) x : ℝ)) < b - a + ε / 2 :=
    hUpperInt.eventually (Iio_mem_nhds (by linarith : b - a < b - a + ε / 2))
  rcases Filter.mem_atTop_sets.1 hUpperEvent with ⟨K, hK⟩
  let k := max K (Nat.ceil (max (4 * margin / ε) (4 * margin / (b - a))))
  have hkUpper : ∫ x in c..c + 1, ((thickenedIndicator (hδ_pos k) (Set.Icc a b) x : ℝ)) <
      b - a + ε / 2 :=
    hK k (le_max_left _ _)
  have hkInner : 2 * δ k < ε / 2 := by
    have hkceil_nat : Nat.ceil (max (4 * margin / ε) (4 * margin / (b - a))) ≤ k :=
      le_max_right _ _
    have hkceil : 4 * margin / ε ≤ (k : ℝ) := by
      exact le_trans (le_max_left _ _) <|
        le_trans (Nat.le_ceil _) (by exact_mod_cast hkceil_nat)
    have hε0 : 0 < ε := hε
    have hden : 0 < (k : ℝ) + 2 := by positivity
    dsimp [δ]
    have hk' : 4 * margin / ε < (k : ℝ) + 2 := by
      have : (4 * margin / ε : ℝ) ≤ k := hkceil
      linarith
    have hk'' : δ k < ε / 4 := by
      have hmul :=
        mul_lt_mul_of_pos_left hk' (show 0 < ε / 4 by positivity)
      have hbound : margin < (ε / 4) * ((k : ℝ) + 2) := by
        have hleft : (ε / 4) * (4 * margin / ε) = margin := by
          field_simp [hε.ne']
        simpa [hleft] using hmul
      exact (div_lt_iff₀ hden).2 hbound
    linarith
  let Finner : Set ℝ := Set.Icc (a + δ k) (b - δ k)
  have hFinner_closed : IsClosed Finner := isClosed_Icc
  have hFinner_nonempty : a + δ k ≤ b - δ k := by
    have hkceil_nat : Nat.ceil (max (4 * margin / ε) (4 * margin / (b - a))) ≤ k :=
      le_max_right _ _
    have hkceil : 4 * margin / (b - a) ≤ (k : ℝ) := by
      exact le_trans (le_max_right _ _) <|
        le_trans (Nat.le_ceil _) (by exact_mod_cast hkceil_nat)
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hden : 0 < (k : ℝ) + 2 := by positivity
    dsimp [δ]
    have hk' : 4 * margin / (b - a) < (k : ℝ) + 2 := by
      have : 4 * margin / (b - a) ≤ (k : ℝ) := hkceil
      linarith
    have hk'' : margin / ((k : ℝ) + 2) < (b - a) / 4 := by
      have hmul :=
        mul_lt_mul_of_pos_left hk' (show 0 < (b - a) / 4 by positivity)
      have hbound : margin < ((b - a) / 4) * ((k : ℝ) + 2) := by
        have hleft : ((b - a) / 4) * (4 * margin / (b - a)) = margin := by
          have hba_ne : (b - a) ≠ 0 := sub_ne_zero.mpr hab.ne'
          field_simp [hba_ne]
        simpa [hleft] using hmul
      exact (div_lt_iff₀ hden).2 hbound
    have : 2 * δ k < b - a := by
      linarith
    linarith
  let upper : UnitAddCircle → ℝ := AddCircle.liftIoc (1 : ℝ) c
    (fun x ↦ ((thickenedIndicator (hδ_pos k) (Set.Icc a b) x : ℝ)))
  let lower : UnitAddCircle → ℝ :=
    AddCircle.liftIoc (1 : ℝ) c (fun x ↦ ((thickenedIndicator (hδ_pos k) Finner x : ℝ)))
  have hUpperMean :
      (∫ x : UnitAddCircle, upper x) =
        ∫ x in c..c + 1, ((thickenedIndicator (hδ_pos k) (Set.Icc a b) x : ℝ)) := by
    simpa [upper] using
      (AddCircle.integral_liftIoc_eq_intervalIntegral
        (T := (1 : ℝ)) (t := c)
        (f := fun x ↦ ((thickenedIndicator (hδ_pos k) (Set.Icc a b) x : ℝ))))
  have hUpperCont : Continuous upper := by
    -- Proof comment: continuity comes from the general seam-free lifting lemma.
    refine continuous_liftIoc_thickenedIndicator (c := c) (hδ := hδ_pos k) ?_ ?_
    · exact leftEndpoint_notMem_thickening_Icc hc_lt_a
        (le_trans (hδ_lt_margin k).le (min_le_left _ _))
    · exact rightEndpoint_notMem_thickening_Icc hb_lt
        (le_trans (hδ_lt_margin k).le (min_le_right _ _))
  have hLowerCont : Continuous lower := by
    -- Both chart endpoints lie outside the thickening of the inner interval.
    refine continuous_liftIoc_thickenedIndicator (c := c) (hδ := hδ_pos k) ?_ ?_
    · exact leftEndpoint_notMem_thickening_Icc (a := a + δ k) (b := b - δ k) (c := c)
        (by linarith [hc_lt_a, hδ_pos k]) (by linarith [hc_lt_a])
    · exact rightEndpoint_notMem_thickening_Icc (a := a + δ k) (b := b - δ k) (c := c)
        (by linarith [hb_lt, hδ_pos k]) (by linarith [hb_lt])
  have hUpperLimit :=
    tendsto_birkhoffAverage_rotation hα hUpperCont x₀
  have hLowerLimit :=
    tendsto_birkhoffAverage_rotation hα hLowerCont x₀
  have hLowerIntegral :
      b - a - ε / 2 <
        ∫ x : UnitAddCircle, lower x ∂(volume : Measure UnitAddCircle) := by
    have hInnerMeasure :
        b - a - 2 * δ k ≤ ∫ x : UnitAddCircle, lower x ∂(volume : Measure UnitAddCircle) := by
      simpa [lower, Finner] using
        le_integral_liftIoc_thickenedIndicator_innerIcc (a := a) (b := b) (c := c)
          (δ := δ k) (hδ := hδ_pos k) hc_lt_a hb_lt hFinner_nonempty
    linarith
  have hEventuallyUpper :
      ∀ᶠ n : ℕ in atTop,
        birkhoffAverage ℝ τ upper n x₀ < b - a + ε := by
    have hkUpperMean : (∫ x : UnitAddCircle, upper x) < b - a + ε / 2 := by
      simpa [hUpperMean] using hkUpper
    exact hUpperLimit.eventually (Iio_mem_nhds (by linarith [hkUpperMean]))
  have hEventuallyLower :
      ∀ᶠ n : ℕ in atTop,
        b - a - ε < birkhoffAverage ℝ τ lower n x₀ := by
    exact hLowerLimit.eventually (Ioi_mem_nhds (by linarith [hLowerIntegral]))
  have hEventually :
      ∀ᶠ n : ℕ in atTop,
        dist
            ((((Finset.range n).filter (fun i : ℕ ↦
                ((AddCircle.equivIoc (1 : ℝ) c) ((((i + 1 : ℕ) : ℝ) * α : ℝ) :
                    UnitAddCircle)).1 ∈ Set.Ico a b)).card : ℝ) / n)
            (b - a) < ε := by
    filter_upwards [hEventuallyUpper, hEventuallyLower] with n hnUpper hnLower
    let s : Set UnitAddCircle :=
      {z | ((AddCircle.equivIoc (1 : ℝ) c) z).1 ∈ Set.Ico a b}
    have hCard :
        (((Finset.range n).filter (fun i : ℕ ↦
            ((AddCircle.equivIoc (1 : ℝ) c) ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle)).1 ∈
              Set.Ico a b)).card : ℝ) / n =
          birkhoffAverage ℝ τ (Set.indicator s (fun _ ↦ (1 : ℝ))) n x₀ := by
      have hFilter :
          (Finset.range n).filter (fun i : ℕ ↦
              ((AddCircle.equivIoc (1 : ℝ) c) ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle)).1 ∈
                Set.Ico a b) =
            (Finset.range n).filter (fun i ↦ x₀ + i • (α : UnitAddCircle) ∈ s) := by
        ext i
        constructor
        · intro hi
          rcases Finset.mem_filter.mp hi with ⟨hiRange, hiMem⟩
          refine Finset.mem_filter.mpr ⟨hiRange, ?_⟩
          have horbit :
              ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle) = x₀ + i • (α : UnitAddCircle) := by
            calc
              ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle)
                  = ((((i + 1) • α : ℝ)) : UnitAddCircle) := by simp [nsmul_eq_mul]
              _ = (i + 1) • (α : UnitAddCircle) := by
                  simpa using (AddCircle.coe_nsmul (p := (1 : ℝ)) (n := i + 1) (x := α))
              _ = x₀ + i • (α : UnitAddCircle) := by
                  simp [x₀, add_assoc, add_left_comm, add_comm, add_nsmul]
          rw [horbit] at hiMem
          simpa [s] using hiMem
        · intro hi
          rcases Finset.mem_filter.mp hi with ⟨hiRange, hiMem⟩
          refine Finset.mem_filter.mpr ⟨hiRange, ?_⟩
          have horbit :
              ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle) = x₀ + i • (α : UnitAddCircle) := by
            calc
              ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle)
                  = ((((i + 1) • α : ℝ)) : UnitAddCircle) := by simp [nsmul_eq_mul]
              _ = (i + 1) • (α : UnitAddCircle) := by
                  simpa using (AddCircle.coe_nsmul (p := (1 : ℝ)) (n := i + 1) (x := α))
              _ = x₀ + i • (α : UnitAddCircle) := by
                  simp [x₀, add_assoc, add_left_comm, add_comm, add_nsmul]
          rw [← horbit] at hiMem
          simpa [s] using hiMem
      symm
      calc
        birkhoffAverage ℝ τ (Set.indicator s (fun _ ↦ (1 : ℝ))) n x₀ =
            (((Finset.range n).filter (fun i ↦ x₀ + i • (α : UnitAddCircle) ∈ s)).card : ℝ) / n := by
              calc
                birkhoffAverage ℝ τ (Set.indicator s (fun _ ↦ (1 : ℝ))) n x₀ =
                    (((Finset.range n).filter (fun i ↦ (τ^[i]) x₀ ∈ s)).card : ℝ) / n := by
                      simpa [τ] using
                        (birkhoffAverage_indicator_eq_card_div (α := α) (s := s) n x₀)
                _ = (((Finset.range n).filter (fun i ↦ x₀ + i • (α : UnitAddCircle) ∈ s)).card : ℝ) / n := by
                      exact congrArg (fun t : Finset ℕ => (t.card : ℝ) / n) <| by
                        ext i
                        simp [τ, add_right_iterate_apply]
        _ = (((Finset.range n).filter (fun i : ℕ ↦
              ((AddCircle.equivIoc (1 : ℝ) c) ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle)).1 ∈
                Set.Ico a b)).card : ℝ) / n := by
              exact congrArg (fun t : Finset ℕ => (t.card : ℝ) / n) hFilter.symm
    have hLowerLe :
        birkhoffAverage ℝ τ lower n x₀ ≤
          birkhoffAverage ℝ τ (Set.indicator s (fun _ ↦ (1 : ℝ))) n x₀ := by
      rw [birkhoffAverage, birkhoffAverage, birkhoffSum, birkhoffSum, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum ?_
      intro i hi
      simpa [lower, s] using
        liftIoc_thickenedIndicator_innerIcc_le_indicator (a := a) (b := b) (c := c)
          (δ := δ k) (hδ := hδ_pos k) ((τ^[i]) x₀)
    have hUpperLe :
        birkhoffAverage ℝ τ (Set.indicator s (fun _ ↦ (1 : ℝ))) n x₀ ≤
          birkhoffAverage ℝ τ upper n x₀ := by
      rw [birkhoffAverage, birkhoffAverage, birkhoffSum, birkhoffSum, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum ?_
      intro i hi
      simpa [upper, s] using
        indicator_le_liftIoc_thickenedIndicator_Icc (a := a) (b := b) (c := c)
          (δ := δ k) (hδ := hδ_pos k) ((τ^[i]) x₀)
    have hMain :
        |(((Finset.range n).filter (fun i : ℕ ↦
            ((AddCircle.equivIoc (1 : ℝ) c) ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle)).1 ∈
              Set.Ico a b)).card : ℝ) / n - (b - a)| < ε := by
      rw [hCard]
      have h1 : b - a - ε <
          birkhoffAverage ℝ τ (Set.indicator s (fun _ ↦ (1 : ℝ))) n x₀ :=
        lt_of_lt_of_le hnLower hLowerLe
      have h2 :
          birkhoffAverage ℝ τ (Set.indicator s (fun _ ↦ (1 : ℝ))) n x₀ < b - a + ε :=
        lt_of_le_of_lt hUpperLe hnUpper
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    simpa [Real.dist_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hMain
  exact Filter.mem_atTop_sets.1 hEventually

/-- For irrational `α` and a nonempty proper half-open interval `[a, b)` in
`[0, 1)`, the fraction of positive indices through `n` for which `Int.fract (i * α)`
lies in the interval converges to its length `b - a`. -/
theorem tendsto_fract_mul_Ico_frequency {α a b : ℝ}
    (hα : Irrational α) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hnot_full : a ≠ 0 ∨ b ≠ 1) :
    Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 1 n).filter (fun i : ℕ ↦
            Int.fract ((i : ℝ) * α) ∈ Set.Ico a b)).card : ℝ) / n)
      atTop
      (𝓝 (b - a)) := by
  let c : ℝ := (a + b - 1) / 2
  have hc_lt_a : c < a := by
    by_contra hca
    have ha_le : a ≤ c := le_of_not_gt hca
    have hineq : a + 1 ≤ b := by
      dsimp [c] at ha_le
      linarith
    have ha_eq : a = 0 := by
      linarith [ha, hb, hineq]
    have hb_eq : b = 1 := by
      linarith [hb, hineq, ha_eq]
    exact hnot_full.elim (fun h0 ↦ h0 ha_eq) (fun h1 ↦ h1 hb_eq)
  have hb_lt : b < c + 1 := by
    by_contra hbc
    have hc_le : c + 1 ≤ b := le_of_not_gt hbc
    have hineq : a + 1 ≤ b := by
      dsimp [c] at hc_le
      linarith
    have ha_eq : a = 0 := by
      linarith [ha, hb, hineq]
    have hb_eq : b = 1 := by
      linarith [hb, hineq, ha_eq]
    exact hnot_full.elim (fun h0 ↦ h0 ha_eq) (fun h1 ↦ h1 hb_eq)
  have hChart :=
    tendsto_chart_Ico_frequency (α := α) (a := a) (b := b) (c := c)
      hα ha hab hc_lt_a hb_lt
  have hEventually :
      (fun n : ℕ ↦
        (((Finset.Icc 1 n).filter (fun i : ℕ ↦
            Int.fract ((i : ℝ) * α) ∈ Set.Ico a b)).card : ℝ) / n)
      =ᶠ[atTop]
        fun n : ℕ ↦
          (((Finset.range n).filter (fun i : ℕ ↦
              ((AddCircle.equivIoc (1 : ℝ) c) ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle)).1 ∈
                Set.Ico a b)).card : ℝ) / n := by
    refine Filter.Eventually.of_forall ?_
    intro n
    have hCard :
        ((Finset.Icc 1 n).filter (fun i : ℕ ↦ Int.fract ((i : ℝ) * α) ∈ Set.Ico a b)).card =
          ((Finset.range n).filter (fun i : ℕ ↦
            Int.fract (((i + 1 : ℕ) : ℝ) * α) ∈ Set.Ico a b)).card := by
      have hImage :
          (Finset.Icc 1 n).filter (fun i : ℕ ↦ Int.fract ((i : ℝ) * α) ∈ Set.Ico a b) =
            ((Finset.range n).filter (fun i : ℕ ↦
                Int.fract (((i + 1 : ℕ) : ℝ) * α) ∈ Set.Ico a b)).image Nat.succ := by
        ext i
        constructor
        · intro hi
          rcases Finset.mem_filter.mp hi with ⟨hiIcc, hiMem⟩
          have hiIcc' := Finset.mem_Icc.mp hiIcc
          have hi_pos : 0 < i := by
            exact lt_of_lt_of_le Nat.zero_lt_one hiIcc'.1
          refine Finset.mem_image.mpr ?_
          refine ⟨i - 1, ?_, by omega⟩
          refine Finset.mem_filter.mpr ?_
          constructor
          · have hsub_lt_i : i - 1 < i := by omega
            have hsub_lt_n : i - 1 < n := lt_of_lt_of_le hsub_lt_i hiIcc'.2
            simpa [Finset.mem_range] using hsub_lt_n
          · have hi_sub : i - 1 + 1 = i := by omega
            simpa [hi_sub] using hiMem
        · intro hi
          rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
          rcases Finset.mem_filter.mp hj with ⟨hjRange, hjMem⟩
          refine Finset.mem_filter.mpr ?_
          constructor
          · have hjRange' : j < n := by simpa [Finset.mem_range] using hjRange
            simp [Finset.mem_Icc, hjRange', Nat.succ_le_iff]
          · simpa using hjMem
      rw [hImage]
      exact Finset.card_image_of_injective _ Nat.succ_injective
    have hFilter :
        (Finset.range n).filter (fun i : ℕ ↦ Int.fract (((i + 1 : ℕ) : ℝ) * α) ∈ Set.Ico a b) =
          (Finset.range n).filter (fun i : ℕ ↦
            ((AddCircle.equivIoc (1 : ℝ) c) ((((i + 1 : ℕ) : ℝ) * α : ℝ) : UnitAddCircle)).1 ∈
              Set.Ico a b) := by
      ext i
      constructor
      · intro hi
        rcases Finset.mem_filter.mp hi with ⟨hiRange, hiMem⟩
        refine Finset.mem_filter.mpr ⟨hiRange, ?_⟩
        exact (fract_mem_Ico_iff_equivIoc_mem_Ico
          (a := a) (b := b) (c := c) (y := (((i + 1 : ℕ) : ℝ) * α)) ha hb hc_lt_a hb_lt.le).1 hiMem
      · intro hi
        rcases Finset.mem_filter.mp hi with ⟨hiRange, hiMem⟩
        refine Finset.mem_filter.mpr ⟨hiRange, ?_⟩
        exact (fract_mem_Ico_iff_equivIoc_mem_Ico
          (a := a) (b := b) (c := c) (y := (((i + 1 : ℕ) : ℝ) * α)) ha hb hc_lt_a hb_lt.le).2 hiMem
    exact (congrArg (fun m : ℕ => (m : ℝ) / n) hCard).trans
      (congrArg (fun t : Finset ℕ => (t.card : ℝ) / n) hFilter)
  exact (tendsto_congr' hEventually).2 hChart

end UnitAddCircle
