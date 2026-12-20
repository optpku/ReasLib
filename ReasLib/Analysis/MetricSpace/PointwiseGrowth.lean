/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Pointwise growth on metric balls

The pointwise growth function takes the supremum of the increments of a real-valued
function above its value at the center of a closed ball. It takes values in
`WithTop ℝ` so it can represent unbounded growth. It vanishes at nonpositive radii
and is monotone in the radius. A Lipschitz bound on a ball bounds the growth on
every smaller ball by the Lipschitz constant times the radius.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 3.
-/

@[expose] public section

noncomputable section

universe u

variable {X : Type u} [MetricSpace X]

/-- The pointwise growth function `ω_f(xBar; t)` is the supremum of the increments
`f y - f xBar` over the closed ball of radius `t` around `xBar`, recorded in `WithTop ℝ` so that
unbounded growth is represented by `⊤`; it is set to `0` for negative radii. -/
def pointwiseGrowthFunction (f : X → ℝ) (xBar : X) (t : ℝ) : WithTop ℝ :=
  if 0 ≤ t then
    sSup ((fun y : X ↦ ((f y - f xBar : ℝ) : WithTop ℝ)) '' Metric.closedBall xBar t)
  else
    0

/-- The growth function is `0` at every negative radius. -/
-- Proof sketch: unfold `pointwiseGrowthFunction` and simplify the defining `if` using `t < 0`.
theorem pointwiseGrowthFunction_eq_zero_of_neg
    {f : X → ℝ} {xBar : X} {t : ℝ} (ht : t < 0) :
    pointwiseGrowthFunction f xBar t = 0 := by
  simp [pointwiseGrowthFunction, not_le_of_gt ht]

/-- The increment at any point of the closed ball is bounded by the pointwise growth function
at that radius. -/
theorem sub_le_pointwiseGrowthFunction_of_mem_closedBall
    {f : X → ℝ} {xBar y : X} {t : ℝ} (hy : y ∈ Metric.closedBall xBar t) :
    ((f y - f xBar : ℝ) : WithTop ℝ) ≤ pointwiseGrowthFunction f xBar t := by
  rw [pointwiseGrowthFunction, ite_eq_left (Metric.nonneg_of_mem_closedBall hy)]
  exact le_csSup ⟨⊤, fun _ _ ↦ le_top⟩
    (Set.mem_image_of_mem (fun z : X ↦ ((f z - f xBar : ℝ) : WithTop ℝ)) hy)

/-- The pointwise growth function vanishes at every nonpositive radius. At radius zero,
the closed ball consists only of the base point, where the increment is zero. -/
theorem pointwiseGrowthFunction_eq_zero_of_nonpos
    (f : X → ℝ) (xBar : X) (t : ℝ) (ht : t ≤ 0) :
    pointwiseGrowthFunction f xBar t = 0 := by
  by_cases hneg : t < 0
  · exact pointwiseGrowthFunction_eq_zero_of_neg hneg
  · have ht0 : t = 0 := le_antisymm ht (le_of_not_gt hneg)
    subst t
    simp [pointwiseGrowthFunction]

/-- The pointwise growth function is monotone in the radius. For nonnegative radii, enlarging
the closed ball can only increase the supremum of the increments. -/
theorem pointwiseGrowthFunction_monotone
    (f : X → ℝ) (xBar : X) :
    Monotone (pointwiseGrowthFunction f xBar) := by
  let S : ℝ → Set (WithTop ℝ) :=
    fun t ↦ (fun y : X ↦ ((f y - f xBar : ℝ) : WithTop ℝ)) '' Metric.closedBall xBar t
  intro t₁ t₂ ht
  by_cases ht₁_nonneg : 0 ≤ t₁
  · have ht₂_nonneg : 0 ≤ t₂ := le_trans ht₁_nonneg ht
    rw [pointwiseGrowthFunction, ite_eq_left ht₁_nonneg, pointwiseGrowthFunction, ite_eq_left ht₂_nonneg]
    change sSup (S t₁) ≤ sSup (S t₂)
    refine csSup_le_csSup ⟨⊤, fun _ _ ↦ le_top⟩ ?_ ?_
    · exact ⟨_, Set.mem_image_of_mem _ (Metric.mem_closedBall_self ht₁_nonneg)⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_image_of_mem _ (Metric.closedBall_subset_closedBall ht hy)
  · rw [pointwiseGrowthFunction_eq_zero_of_nonpos f xBar t₁ (le_of_not_ge ht₁_nonneg)]
    by_cases ht₂_nonneg : 0 ≤ t₂
    · have hcenter : xBar ∈ Metric.closedBall xBar t₂ :=
        Metric.mem_closedBall_self ht₂_nonneg
      simpa using sub_le_pointwiseGrowthFunction_of_mem_closedBall (f := f) hcenter
    · rw [pointwiseGrowthFunction_eq_zero_of_nonpos f xBar t₂ (le_of_not_ge ht₂_nonneg)]

/-- An increment from the base point is bounded by the pointwise growth function at the
distance to that point, since the point lies in the closed ball of that radius. -/
theorem sub_le_pointwiseGrowthFunction_dist
    (f : X → ℝ) (xBar x : X) :
    ((f x - f xBar : ℝ) : WithTop ℝ) ≤ pointwiseGrowthFunction f xBar (dist x xBar) :=
  sub_le_pointwiseGrowthFunction_of_mem_closedBall (Metric.mem_closedBall.mpr le_rfl)

/-- If `f` is `M`-Lipschitz on the closed ball `Metric.closedBall xStar R`, then the pointwise
growth function at every radius `r ∈ [0, R]` is bounded by `(M : ℝ) * r`. -/
theorem pointwiseGrowthFunction_le_lipschitz_mul
    {f : X → ℝ} {xStar : X} {r R : ℝ} {M : NNReal}
    (hLip : LipschitzOnWith M f (Metric.closedBall xStar R))
    (hr_nonneg : 0 ≤ r) (hrR : r ≤ R) :
    pointwiseGrowthFunction f xStar r ≤ (((M : ℝ) * r : ℝ) : WithTop ℝ) := by
  rw [pointwiseGrowthFunction, ite_eq_left hr_nonneg]
  refine csSup_le ?_ ?_
  · refine ⟨0, ?_⟩
    simpa using Set.mem_image_of_mem
      (fun y : X ↦ ((f y - f xStar : ℝ) : WithTop ℝ))
      (Metric.mem_closedBall_self hr_nonneg)
  · rintro _ ⟨y, hy, rfl⟩
    have hyR : y ∈ Metric.closedBall xStar R :=
      Metric.closedBall_subset_closedBall hrR hy
    have hxStarR : xStar ∈ Metric.closedBall xStar R :=
      Metric.mem_closedBall_self (le_trans hr_nonneg hrR)
    have hy_dist : dist y xStar ≤ r := by
      simpa [Metric.mem_closedBall] using hy
    have hy_gap : f y - f xStar ≤ (M : ℝ) * r := by
      have hy_lip : f y ≤ f xStar + (M : ℝ) * dist y xStar :=
        hLip.le_add_mul hyR hxStarR
      have hy_mul : (M : ℝ) * dist y xStar ≤ (M : ℝ) * r :=
        mul_le_mul_of_nonneg_left hy_dist M.2
      linarith
    change ((f y - f xStar : ℝ) : WithTop ℝ) ≤
        (((M : ℝ) * r : ℝ) : WithTop ℝ)
    exact_mod_cast hy_gap

end
