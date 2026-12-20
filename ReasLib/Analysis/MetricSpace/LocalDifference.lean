/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MetricSpace.Lipschitz

/-!
# Local difference estimates

`LocalDifferenceEstimateAt` bounds the change from a fixed base point by a
constant times the distance to that point. `NeighborhoodLipschitzEstimateAt`
requires the bound for every pair of points in an open ball. The pairwise
bound implies the estimate at the base point and is equivalent to local
Lipschitz continuity there.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 7.
-/

@[expose] public section

variable {X E : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E]

/-- `F` satisfies a local first-order difference estimate at `xStar` when some positive-radius
ball around `xStar` carries a positive linear bound for `‖F x - F xStar‖`. -/
def LocalDifferenceEstimateAt (F : X → E) (xStar : X) : Prop :=
  ∃ δ : {δ : ℝ // 0 < δ}, ∃ c : {c : ℝ // 0 < c},
    ∀ x : X,
      x ∈ Metric.ball xStar δ.1 →
        ‖F x - F xStar‖ ≤ c.1 * ‖x - xStar‖

/-- `F` is locally Lipschitz on a ball around `xStar` when nearby points satisfy a positive
linear difference bound. -/
def NeighborhoodLipschitzEstimateAt
    (F : X → E) (xStar : X) : Prop :=
  ∃ δ : {δ : ℝ // 0 < δ}, ∃ c : {c : ℝ // 0 < c},
    ∀ x y : X,
      x ∈ Metric.ball xStar δ.1 →
        y ∈ Metric.ball xStar δ.1 →
          ‖F x - F y‖ ≤ c.1 * ‖x - y‖

/-- A neighborhood Lipschitz estimate yields the corresponding one-point difference estimate by
specializing one argument to `xStar`. -/
theorem NeighborhoodLipschitzEstimateAt.localDifferenceEstimateAt
    {F : X → E} {xStar : X}
    (hF : NeighborhoodLipschitzEstimateAt F xStar) :
    LocalDifferenceEstimateAt F xStar := by
  rcases hF with ⟨δ, c, hF⟩
  refine ⟨δ, c, ?_⟩
  intro x hx
  exact hF x xStar hx (Metric.mem_ball_self δ.2)

/-- A positive pairwise norm bound on an open ball is equivalent to local Lipschitz continuity
at its center. The closed-ball formulation can use a smaller radius. -/
theorem neighborhoodLipschitzEstimateAt_iff_locallyLipschitzAt {F : X → E} {xStar : X} :
    NeighborhoodLipschitzEstimateAt F xStar ↔ LocallyLipschitzAt F xStar := by
  rw [locallyLipschitzAt_iff]
  constructor
  · rintro ⟨δ, c, hF⟩
    refine ⟨δ.1 / 2, half_pos δ.2, ⟨c.1, c.2.le⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
    have hsub : Metric.closedBall xStar (δ.1 / 2) ⊆ Metric.ball xStar δ.1 :=
      Metric.closedBall_subset_ball (half_lt_self δ.2)
    intro x hx y hy
    change dist (F x) (F y) ≤ c.1 * dist x y
    simpa only [dist_eq_norm] using hF x y (hsub hx) (hsub hy)
  · rintro ⟨δ, hδ, K, hK⟩
    refine ⟨⟨δ, hδ⟩, ⟨(K : ℝ) + 1, add_pos_of_nonneg_of_pos K.2 zero_lt_one⟩, ?_⟩
    intro x y hx hy
    have h := hK.dist_le_mul x (Metric.ball_subset_closedBall hx)
      y (Metric.ball_subset_closedBall hy)
    simp only [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
