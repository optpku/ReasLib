/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

universe u

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine line of continuous real-linear functionals is unbounded if its direction
has a nonzero evaluation. -/
lemma not_isBounded_range_add_smul_of_eval_ne_zero
    {g v : StrongDual ℝ E} {z : E} (hz : v z ≠ 0) :
    ¬ IsBounded (Set.range fun β : ℝ => g + β • v) := by
  -- Evaluate the affine line at the witness point; boundedness would descend to a real affine
  -- line with nonzero slope.
  intro hbounded
  have himage :
      IsBounded ((fun h : StrongDual ℝ E ↦ h z) '' Set.range (fun β : ℝ => g + β • v)) :=
    (ContinuousLinearMap.lipschitz_apply z).isBounded_image hbounded
  have himage_eq :
      (fun h : StrongDual ℝ E ↦ h z) '' Set.range (fun β : ℝ => g + β • v) =
        Set.range (fun β : ℝ => g z + β * v z) := by
    ext t
    constructor
    · rintro ⟨h, ⟨β, rfl⟩, rfl⟩
      refine ⟨β, ?_⟩
      simp [smul_eq_mul]
    · rintro ⟨β, rfl⟩
      refine ⟨g + β • v, ⟨β, rfl⟩, ?_⟩
      simp [smul_eq_mul]
  rw [himage_eq] at himage
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp himage
  have hR_nonneg : 0 ≤ R := by
    have hmem : g z ∈ Metric.closedBall (0 : ℝ) R := hR ⟨0, by simp⟩
    have hnorm : ‖g z‖ ≤ R := by
      simpa [Metric.closedBall, dist_eq_norm] using hmem
    exact le_trans (norm_nonneg (g z)) hnorm
  let β : ℝ := (R + |g z| + 1) / v z
  have hβmul : β * v z = R + |g z| + 1 := by
    dsimp [β]
    field_simp [hz]
  have hmem : g z + β * v z ∈ Metric.closedBall (0 : ℝ) R := hR ⟨β, rfl⟩
  have hnorm : ‖g z + β * v z‖ ≤ R := by
    simpa [Metric.closedBall, dist_eq_norm] using hmem
  have hnonneg : 0 ≤ g z + (R + |g z| + 1) := by
    nlinarith [neg_abs_le (g z), hR_nonneg]
  have hgt : R < g z + (R + |g z| + 1) := by
    nlinarith [neg_abs_le (g z)]
  rw [hβmul, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hnorm
  linarith

/-- A continuous real-linear functional with norm greater than one has an evaluation
strictly greater than the norm of its argument. -/
lemma exists_eval_sub_norm_pos_of_one_lt_norm
    {y : StrongDual ℝ E} (hy : 1 < ‖y‖) :
    ∃ x : E, 0 < y x - ‖x‖ := by
  -- Choose a point where the functional grows faster than the unit slope `‖x‖`.
  rcases y.exists_mul_lt_of_lt_opNorm (zero_le_one : 0 ≤ (1 : ℝ)) hy with ⟨x, hx⟩
  have hx' : ‖x‖ < ‖y x‖ := by simpa using hx
  by_cases hsign : 0 ≤ y x
  · -- In the nonnegative case, `|y x| = y x`, so the gap is already positive.
    refine ⟨x, ?_⟩
    calc
      0 < ‖y x‖ - ‖x‖ := sub_pos.mpr hx'
      _ = y x - ‖x‖ := by rw [Real.norm_of_nonneg hsign]
  · -- Otherwise replace `x` by `-x` so that the evaluation becomes positive.
    refine ⟨-x, ?_⟩
    have hneg : y x < 0 := lt_of_not_ge hsign
    calc
      0 < ‖y x‖ - ‖x‖ := sub_pos.mpr hx'
      _ = (-y x) - ‖x‖ := by rw [Real.norm_eq_abs, abs_of_neg hneg]
      _ = y (-x) - ‖-x‖ := by simp
