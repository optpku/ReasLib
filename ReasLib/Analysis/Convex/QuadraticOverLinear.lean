/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Tactic.NormNum

/-!
# The quadratic-over-linear function

The extended-real quadratic perspective is `s² / t` for `t > 0`,
zero at the origin, and positive infinity elsewhere. In the coordinate
normalization `ξ₁² / (2 ξ₀)` it is the support function of the hypograph
`η₀ + η₁² / 2 ≤ 0`. This representation gives convexity.

The function is continuous at its nonzero finite points and lower
semicontinuous at the origin. At the origin, limits along rays with
positive denominator are zero, while parabolic approaches can give any
strictly positive limit and thus show discontinuity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 10.
-/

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
  rw [quadratic_over_linear, ite_eq_left ht]

/-- At the origin, the quadratic-over-linear function takes the value `0`. -/
@[simp] public theorem quadratic_over_linear_zero_zero :
    quadratic_over_linear (0, 0) = 0 := by
  rw [quadratic_over_linear, ite_eq_right (by norm_num : ¬ 0 < (0 : ℝ)), ite_eq_left ⟨rfl, rfl⟩]

/-- When `t ≤ 0` and `(s, t)` is not the origin, the quadratic-over-linear function
takes the value `⊤`. -/
public theorem quadratic_over_linear_of_nonpos_of_ne_origin {s t : ℝ} (ht : t ≤ 0)
    (hst : (s, t) ≠ (0, 0)) :
    quadratic_over_linear (s, t) = ⊤ := by
  have hst' : ¬ (s = 0 ∧ t = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hst rfl
  rw [quadratic_over_linear, ite_eq_right (not_lt_of_ge ht), ite_eq_right hst']

/-- The quadratic-over-linear function never takes the value `⊥`. -/
public theorem quadratic_over_linear_ne_bot (s t : ℝ) : quadratic_over_linear (s, t) ≠ ⊥ := by
  -- Unfold the piecewise definition and check each branch directly.
  by_cases ht : 0 < t
  · rw [quadratic_over_linear_of_pos ht]
    exact EReal.coe_ne_bot _
  · by_cases hzero : s = 0 ∧ t = 0
    · simp [quadratic_over_linear, ht, hzero]
    · simp [quadratic_over_linear, ht, hzero]
