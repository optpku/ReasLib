/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Midpoint bounds for integrals of convex functions

A real convex function on a closed unit interval is interval integrable.
Continuity in the interior provides measurability, and endpoint and
midpoint values give uniform bounds. Averaging the convexity inequality
for pairs symmetric about the midpoint shows that the midpoint value
is at most the integral over the unit interval.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 6.
-/

public section

open MeasureTheory
open scoped Interval

/-- On a centered unit cell, convexity bounds the function from above by
the larger endpoint value. -/
-- Proof idea: apply the interval maximum principle for convex functions directly on the cell.
private lemma centered_cell_upper_bound (ξ : ℝ → ℝ) (m x : ℝ)
    (hcell :
      ConvexOn ℝ (Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))) ξ)
    (hx : x ∈ Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))) :
    ξ x ≤ max (ξ (m - (1 / 2 : ℝ))) (ξ (m + (1 / 2 : ℝ))) := by
  -- The whole centered cell lies between its two endpoints, so the standard convex interval
  -- maximum principle applies without further decomposition.
  exact hcell.le_max_of_mem_Icc
    (by constructor <;> linarith)
    (by constructor <;> linarith)
    hx

/-- On the left half of a centered unit cell, convexity gives a uniform
lower bound from the midpoint and the right endpoint. -/
-- Proof idea: compare the secant through `x,m` with the secant through `m,m+1/2`; after
-- rearranging, the midpoint and right endpoint control the whole left half.
private lemma centered_cell_left_lower_bound (ξ : ℝ → ℝ) (m x : ℝ)
    (hcell :
      ConvexOn ℝ (Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))) ξ)
    (hx_left : x ∈ Set.Icc (m - (1 / 2 : ℝ)) m) :
    min (ξ m) (2 * ξ m - ξ (m + (1 / 2 : ℝ))) ≤ ξ x := by
  by_cases hxm : x = m
  · -- At the midpoint itself, the claimed lower bound is immediate.
    subst hxm
    exact min_le_left _ _
  · -- On the strict left half, the secant through `x,m` sits above the secant through
    -- `m,m + 1 / 2`, so the affine lower line through `m` and `m + 1 / 2` controls `ξ x`.
    have hxm_lt : x < m := lt_of_le_of_ne hx_left.2 hxm
    have hx_cell : x ∈ Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) := by
      exact ⟨hx_left.1, by linarith [hx_left.2]⟩
    have hz_cell : m + (1 / 2 : ℝ) ∈ Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) := by
      constructor <;> linarith
    have hsecant := hcell.secant_mono_aux1 hx_cell hz_cell hxm_lt (by linarith)
    let t : ℝ := 2 * (m - x)
    have ht0 : 0 ≤ t := by
      dsimp [t]
      nlinarith [hx_left.2]
    have ht1 : t ≤ 1 := by
      dsimp [t]
      nlinarith [hx_left.1]
    have hline :
        (1 - t) * ξ m + t * (2 * ξ m - ξ (m + (1 / 2 : ℝ))) ≤ ξ x := by
      dsimp [t] at *
      nlinarith
    by_cases horder : ξ m ≤ 2 * ξ m - ξ (m + (1 / 2 : ℝ))
    · -- If the midpoint value is the smaller endpoint datum, the affine lower line stays above it.
      rw [min_eq_left horder]
      have havg :
          ξ m ≤ (1 - t) * ξ m + t * (2 * ξ m - ξ (m + (1 / 2 : ℝ))) := by
        nlinarith
      exact havg.trans hline
    · -- Otherwise the reflected endpoint datum is the minimum, and the same affine line stays above
      -- that smaller value on the whole left half-cell.
      have horder' : 2 * ξ m - ξ (m + (1 / 2 : ℝ)) ≤ ξ m := le_of_not_ge horder
      rw [min_eq_right horder']
      have havg :
          2 * ξ m - ξ (m + (1 / 2 : ℝ)) ≤
            (1 - t) * ξ m + t * (2 * ξ m - ξ (m + (1 / 2 : ℝ))) := by
        nlinarith
      exact havg.trans hline

/-- On the right half of a centered unit cell, convexity gives a uniform
lower bound from the midpoint and the left endpoint. -/
-- Proof idea: compare the secant through `m,x` with the secant through `m-1/2,m`; after
-- rearranging, the midpoint and left endpoint control the whole right half.
private lemma centered_cell_right_lower_bound (ξ : ℝ → ℝ) (m x : ℝ)
    (hcell :
      ConvexOn ℝ (Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))) ξ)
    (hx_right : x ∈ Set.Icc m (m + (1 / 2 : ℝ))) :
    min (ξ m) (2 * ξ m - ξ (m - (1 / 2 : ℝ))) ≤ ξ x := by
  by_cases hxm : x = m
  · -- At the midpoint itself, the claimed lower bound is immediate.
    subst hxm
    exact min_le_left _ _
  · -- On the strict right half, the secant through `m - 1 / 2,m` sits below the secant through
    -- `m,x`, so the affine lower line through `m - 1 / 2` and `m` controls `ξ x`.
    have hmx_ne : m ≠ x := by
      intro hmx
      exact hxm hmx.symm
    have hmx_lt : m < x := lt_of_le_of_ne hx_right.1 hmx_ne
    have hx_cell : x ∈ Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) := by
      exact ⟨by linarith [hx_right.1], hx_right.2⟩
    have hx0_cell : m - (1 / 2 : ℝ) ∈ Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) := by
      constructor <;> linarith
    have hsecant := hcell.secant_mono_aux1 hx0_cell hx_cell (by linarith) hmx_lt
    let t : ℝ := 2 * (x - m)
    have ht0 : 0 ≤ t := by
      dsimp [t]
      nlinarith [hx_right.1]
    have ht1 : t ≤ 1 := by
      dsimp [t]
      nlinarith [hx_right.2]
    have hline :
        (1 - t) * ξ m + t * (2 * ξ m - ξ (m - (1 / 2 : ℝ))) ≤ ξ x := by
      dsimp [t] at *
      nlinarith
    by_cases horder : ξ m ≤ 2 * ξ m - ξ (m - (1 / 2 : ℝ))
    · -- If the midpoint value is the smaller endpoint datum, the affine lower line stays above it.
      rw [min_eq_left horder]
      have havg :
          ξ m ≤ (1 - t) * ξ m + t * (2 * ξ m - ξ (m - (1 / 2 : ℝ))) := by
        nlinarith
      exact havg.trans hline
    · -- Otherwise the reflected endpoint datum is the minimum, and the same affine line stays above
      -- that smaller value on the whole right half-cell.
      have horder' : 2 * ξ m - ξ (m - (1 / 2 : ℝ)) ≤ ξ m := le_of_not_ge horder
      rw [min_eq_right horder']
      have havg :
          2 * ξ m - ξ (m - (1 / 2 : ℝ)) ≤
            (1 - t) * ξ m + t * (2 * ξ m - ξ (m - (1 / 2 : ℝ))) := by
        nlinarith
      exact havg.trans hline

/-- Convexity on a centered unit cell makes the function interval
integrable there. -/
-- Proof idea: continuity on the open cell gives measurability a.e.; the previous endpoint and
-- midpoint bounds produce a uniform bound on the whole closed cell, so bounded measurable
-- functions are integrable on that finite interval.
lemma ConvexOn.intervalIntegrable_centeredUnitInterval (ξ : ℝ → ℝ) (m : ℝ)
    (hcell :
      ConvexOn ℝ (Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))) ξ) :
    IntervalIntegrable ξ volume (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) := by
  have hab : m - (1 / 2 : ℝ) ≤ m + (1 / 2 : ℝ) := by
    linarith
  have hopen :
      ConvexOn ℝ (Set.Ioo (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))) ξ := by
    refine hcell.subset ?_ (convex_Ioo _ _)
    intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  -- Convexity on the open cell gives the measurability needed for the bounded-integrability route.
  have hmeas :
      AEStronglyMeasurable ξ
        (volume.restrict (Set.Ioo (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)))) :=
    (hopen.continuousOn isOpen_Ioo).aestronglyMeasurable measurableSet_Ioo
  let lower : ℝ :=
    min (min (ξ m) (2 * ξ m - ξ (m + (1 / 2 : ℝ))))
      (min (ξ m) (2 * ξ m - ξ (m - (1 / 2 : ℝ))))
  let upper : ℝ := max (ξ (m - (1 / 2 : ℝ))) (ξ (m + (1 / 2 : ℝ)))
  -- The endpoint and midpoint bounds from the previous helpers give a uniform bound on the open
  -- cell, which is enough because the open interval has finite volume.
  have hbounded :
      ∀ᵐ x ∂volume.restrict (Set.Ioo (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))),
        ‖ξ x‖ ≤ |lower| + |upper| := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    have hx_cell : x ∈ Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) := ⟨hx.1.le, hx.2.le⟩
    have hupper : ξ x ≤ upper := centered_cell_upper_bound ξ m x hcell hx_cell
    have hlower : lower ≤ ξ x := by
      by_cases hxm : x ≤ m
      · have hx_left : x ∈ Set.Icc (m - (1 / 2 : ℝ)) m := ⟨hx_cell.1, hxm⟩
        exact (min_le_left _ _).trans
          (centered_cell_left_lower_bound ξ m x hcell hx_left)
      · have hmx : m ≤ x := le_of_not_ge hxm
        have hx_right : x ∈ Set.Icc m (m + (1 / 2 : ℝ)) := ⟨hmx, hx_cell.2⟩
        exact (min_le_right _ _).trans
          (centered_cell_right_lower_bound ξ m x hcell hx_right)
    have hneg :
        -(|lower| + |upper|) ≤ ξ x := by
      have hbound_left : -(|lower| + |upper|) ≤ -|lower| := by
        nlinarith [abs_nonneg upper]
      exact le_trans hbound_left (le_trans (neg_abs_le lower) hlower)
    have hpos :
        ξ x ≤ |lower| + |upper| := by
      calc
        ξ x ≤ upper := hupper
        _ ≤ |upper| := le_abs_self upper
        _ ≤ |lower| + |upper| := by nlinarith [abs_nonneg lower]
    simpa [Real.norm_eq_abs] using abs_le.2 ⟨hneg, hpos⟩
  exact
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) (f := ξ) hab).2
      ⟨hmeas, HasFiniteIntegral.restrict_of_bounded (C := |lower| + |upper|)
        measure_Ioo_lt_top hbounded⟩

/-- Convexity on a centered unit cell bounds the midpoint by each
symmetric pair of points. -/
-- Proof idea: evaluate the defining convexity inequality at the symmetric points `m - t` and
-- `m + t` with equal weights `1 / 2`.
private lemma centeredCellMidpointPairBound (ξ : ℝ → ℝ) (m t : ℝ)
    (hcell :
      ConvexOn ℝ (Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))) ξ)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ)) :
    2 * ξ m ≤ ξ (m - t) + ξ (m + t) := by
  have hleft : m - t ∈ Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) := by
    constructor
    · linarith [ht.2]
    · linarith [ht.1]
  have hright : m + t ∈ Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) := by
    constructor
    · linarith [ht.1]
    · linarith [ht.2]
  -- The midpoint is the average of the symmetric pair, so the `1 / 2, 1 / 2` convexity
  -- inequality becomes the desired two-point lower bound after clearing denominators.
  have hconv :
      ξ ((1 / 2 : ℝ) • (m - t) + (1 / 2 : ℝ) • (m + t)) ≤
        (1 / 2 : ℝ) • ξ (m - t) + (1 / 2 : ℝ) • ξ (m + t) := by
    exact hcell.2 hleft hright (by norm_num) (by norm_num) (by norm_num)
  dsimp [smul_eq_mul] at hconv
  ring_nf at hconv ⊢
  nlinarith

/-- On a centered unit cell, the midpoint value is bounded by the cell
average. -/
-- Proof idea: integrate the two-point convexity inequality
-- `2 ξ(m) ≤ ξ(m - t) + ξ(m + t)` on `t ∈ [0, 1 / 2]`, then rewrite the two translated integrals
-- back to the left and right half-cells and merge them.
lemma ConvexOn.midpoint_le_integral_centeredUnitInterval (ξ : ℝ → ℝ) (m : ℝ)
    (hcell :
      ConvexOn ℝ (Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))) ξ) :
    ξ m ≤ ∫ x in (m - (1 / 2 : ℝ))..(m + (1 / 2 : ℝ)), ξ x := by
  have hcell_int :
      IntervalIntegrable ξ volume (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) :=
    ConvexOn.intervalIntegrable_centeredUnitInterval (ξ := ξ) (m := m) hcell
  have hsub_half :
      Set.uIoc (0 : ℝ) (1 / 2 : ℝ) ⊆ Set.uIoc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    rw [Set.uIoc_of_le (by norm_num), Set.uIoc_of_le (by norm_num)]
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  -- Transport the full-cell integrability to the two translated half-cell parametrizations.
  have hleft_full :
      IntervalIntegrable (fun t ↦ ξ (m - t)) volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    simpa using (hcell_int.comp_sub_left m).symm
  have hright_full :
      IntervalIntegrable (fun t ↦ ξ (m + t)) volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    simpa [add_comm] using hcell_int.comp_add_right m
  have hleft_half :
      IntervalIntegrable (fun t ↦ ξ (m - t)) volume (0 : ℝ) (1 / 2 : ℝ) :=
    hleft_full.mono_set' hsub_half
  have hright_half :
      IntervalIntegrable (fun t ↦ ξ (m + t)) volume (0 : ℝ) (1 / 2 : ℝ) :=
    hright_full.mono_set' hsub_half
  have hpair_half :
      IntervalIntegrable (fun t ↦ ξ (m - t) + ξ (m + t)) volume (0 : ℝ) (1 / 2 : ℝ) :=
    hleft_half.add hright_half
  -- Integrate the symmetric convexity inequality on `[0, 1 / 2]`.
  have hmid :
      ξ m ≤
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), ξ (m - t)) +
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ξ (m + t) := by
    have hmono :
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (2 * ξ m) ≤
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (ξ (m - t) + ξ (m + t)) := by
      refine intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
        (f := fun _ ↦ 2 * ξ m) (g := fun t ↦ ξ (m - t) + ξ (m + t)) (by norm_num)
        ?_ hpair_half ?_
      · simp
      · intro t ht
        simpa using centeredCellMidpointPairBound (ξ := ξ) (m := m) (t := t) hcell ht
    calc
      ξ m = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (2 * ξ m) := by
        simp [intervalIntegral.integral_const]
      _ ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (ξ (m - t) + ξ (m + t)) := hmono
      _ =
          (∫ t in (0 : ℝ)..(1 / 2 : ℝ), ξ (m - t)) +
            ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ξ (m + t) := by
            rw [intervalIntegral.integral_add hleft_half hright_half]
  have hleft_cell :
      IntervalIntegrable ξ volume (m - (1 / 2 : ℝ)) m := by
    refine hcell_int.mono_set' ?_
    rw [Set.uIoc_of_le (by linarith), Set.uIoc_of_le (by linarith)]
    intro x hx
    exact ⟨hx.1, hx.2.trans (by linarith)⟩
  have hright_cell :
      IntervalIntegrable ξ volume m (m + (1 / 2 : ℝ)) := by
    refine hcell_int.mono_set' ?_
    rw [Set.uIoc_of_le (by linarith), Set.uIoc_of_le (by linarith)]
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  -- Rewrite the translated half-cell integrals back to the original cell and merge the adjacent
  -- intervals.
  calc
    ξ m ≤
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), ξ (m - t)) +
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ξ (m + t) := hmid
    _ = (∫ x in (m - (1 / 2 : ℝ))..m, ξ x) + ∫ x in m..(m + (1 / 2 : ℝ)), ξ x := by
      rw [intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_add_left]
      simp
    _ = ∫ x in (m - (1 / 2 : ℝ))..(m + (1 / 2 : ℝ)), ξ x := by
      rw [intervalIntegral.integral_add_adjacent_intervals hleft_cell hright_cell]
