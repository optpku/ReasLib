/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

public noncomputable section

/-- The extended-real quadratic-over-linear function equals `s² / t` when `t > 0`,
is zero at the origin, and is `⊤` elsewhere. -/
public def quadratic_over_linear : ℝ × ℝ → EReal :=
  fun p ↦
    if 0 < p.2 then
      ((p.1 ^ (2 : ℕ) / p.2 : ℝ) : EReal)
    else if p.1 = 0 ∧ p.2 = 0 then
      0
    else
      ⊤

/-- Evaluating the quadratic-over-linear function gives its defining piecewise formula. -/
@[simp] public theorem quadratic_over_linear_apply (s t : ℝ) :
    quadratic_over_linear (s, t) =
      if 0 < t then
        ((s ^ (2 : ℕ) / t : ℝ) : EReal)
      else if s = 0 ∧ t = 0 then
        0
      else
        ⊤ := by
  rw [quadratic_over_linear]

/-- The quadratic-over-linear function equals its defining piecewise expression. -/
@[simp] public theorem quadratic_over_linear_def :
    (quadratic_over_linear : ℝ × ℝ → EReal) =
      fun p ↦
        if 0 < p.2 then
          ((p.1 ^ (2 : ℕ) / p.2 : ℝ) : EReal)
        else if p.1 = 0 ∧ p.2 = 0 then
          0
        else
          ⊤ := by
  rfl

/-- On the half-plane `t > 0`, the quadratic-over-linear function agrees with its finite
quadratic branch. -/
public theorem quadratic_over_linear_of_pos {s t : ℝ} (ht : 0 < t) :
    quadratic_over_linear (s, t) = ((s ^ (2 : ℕ) / t : ℝ) : EReal) := by
  rw [quadratic_over_linear, if_pos ht]

/-- At the origin, the quadratic-over-linear function takes the value `0`. -/
@[simp] public theorem quadratic_over_linear_zero_zero :
    quadratic_over_linear (0, 0) = 0 := by
  rw [quadratic_over_linear, if_neg (by norm_num : ¬ 0 < (0 : ℝ)), if_pos ⟨rfl, rfl⟩]

/-- When `t ≤ 0` and `(s, t)` is not the origin, the quadratic-over-linear function
takes the value `⊤`. -/
public theorem quadratic_over_linear_of_nonpos_of_ne_origin {s t : ℝ} (ht : t ≤ 0)
    (hst : (s, t) ≠ (0, 0)) :
    quadratic_over_linear (s, t) = ⊤ := by
  have hst' : ¬ (s = 0 ∧ t = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hst rfl
  rw [quadratic_over_linear, if_neg (not_lt_of_ge ht), if_neg hst']

/-- The quadratic-over-linear function never takes the value `⊥`. -/
public theorem quadratic_over_linear_ne_bot (s t : ℝ) : quadratic_over_linear (s, t) ≠ ⊥ := by
  -- Unfold the piecewise definition and check each branch directly.
  by_cases ht : 0 < t
  · rw [quadratic_over_linear_of_pos ht]
    exact EReal.coe_ne_bot _
  · by_cases hzero : s = 0 ∧ t = 0
    · simp [quadratic_over_linear, ht, hzero]
    · simp [quadratic_over_linear, ht, hzero]
