/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.DescentDirection
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating descent for a scalar quadratic

For the objective `J(x) = x ^ 2`, the prescribed directions give strict local
descent and the chosen steps strictly decrease the objective values. The iterates
alternate in sign with magnitude `1 + 1 / 2 ^ v`, so they stay away from the
minimizer at zero.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
-/

public section

noncomputable section

namespace LineSearch
namespace AlternatingDescent

/-- The quadratic objective is `J(x) = x ^ 2`. -/
@[expose]
def objective : ℝ → ℝ :=
  fun x ↦ x ^ 2

/-- The prescribed descent directions alternate as
`p_v = (-1 : ℝ) ^ (v + 1)`. -/
@[expose]
def direction : ℕ → ℝ :=
  fun v ↦ (-1 : ℝ) ^ (v + 1)

/-- The prescribed step lengths are
`τ_v = 2 + 3 / (2 : ℝ) ^ (v + 1)`. -/
@[expose]
def stepSize : ℕ → ℝ :=
  fun v ↦ 2 + 3 / (2 : ℝ) ^ (v + 1)

/-- The iterates start at `x_0 = 2` and follow the update
`x_(v + 1) = x_v + τ_v * p_v`. -/
@[expose]
def iterate : ℕ → ℝ
  | 0 => 2
  | v + 1 => iterate v + stepSize v • direction v

/-- Every prescribed step length is positive. -/
theorem stepSize_pos (v : ℕ) :
    0 < stepSize v := by
  -- Unfold the concrete step length and use positivity of the denominator.
  dsimp [stepSize]
  positivity

/-- The zeroth iterate is `x_0 = 2`. -/
theorem iterate_zero :
    iterate 0 = 2 := by
  -- The initial iterate is the defining base case of `iterate`.
  rfl

/-- The successor iterate is obtained from the prescribed step
length and descent direction. -/
theorem iterate_succ (v : ℕ) :
    iterate (v + 1) = iterate v + stepSize v • direction v := by
  -- The update rule is the defining recursive step of `iterate`.
  rfl

/-- The signed closed form of the iterate is
`x_v = (-1 : ℝ) ^ v * (1 + 1 / (2 : ℝ) ^ v)`. -/
theorem iterate_eq_signed_radius (v : ℕ) :
    iterate v = (-1 : ℝ) ^ v * (1 + 1 / (2 : ℝ) ^ v) := by
  induction v with
  | zero =>
      -- The base iterate is exactly the claimed radius `2 = 1 + 1`.
      norm_num [iterate_zero]
  | succ v ih =>
      -- Expand one update step and normalize the resulting rational identity.
      rw [iterate_succ, ih]
      simp only [stepSize, direction, smul_eq_mul, pow_succ]
      have hpow : (2 : ℝ) ^ v ≠ 0 := by
        positivity
      field_simp [hpow]
      ring

/-- At every iterate the prescribed direction gives strict descent for the
quadratic objective for all sufficiently small positive steps. -/
theorem direction_isLocalDescentDirection (v : ℕ) :
    LineSearch.IsLocalDescentDirection objective (iterate v) (direction v) := by
  rw [LineSearch.isLocalDescentDirection_iff]
  refine ⟨1, by norm_num, ?_⟩
  intro τ hτpos hτlt
  let radius : ℝ := 1 + 1 / (2 : ℝ) ^ v
  have hradius_gt_one : 1 < radius := by
    -- The closed form shows each iterate has radius strictly larger than `1`.
    dsimp [radius]
    have hfrac_pos : 0 < 1 / (2 : ℝ) ^ v := by
      positivity
    nlinarith
  have hsub_pos : 0 < radius - τ := by
    linarith
  have hsq : (radius - τ) ^ 2 < radius ^ 2 := by
    -- Moving a positive distance `τ` inward strictly reduces the squared radius.
    simpa only [pow_two] using mul_self_lt_mul_self hsub_pos.le (sub_lt_self radius hτpos)
  have hsign : (((-1 : ℝ) ^ v) ^ 2) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hnext :
      objective (iterate v + τ • direction v) = (radius - τ) ^ 2 := by
    -- Rewrite the updated iterate as the same sign times the reduced radius.
    rw [objective, iterate_eq_signed_radius, direction]
    simp only [smul_eq_mul, radius]
    calc
      (((-1 : ℝ) ^ v * (1 + 1 / (2 : ℝ) ^ v) + τ * (-1 : ℝ) ^ (v + 1)) ^ 2)
          = (((-1 : ℝ) ^ v * ((1 + 1 / (2 : ℝ) ^ v) - τ)) ^ 2) := by
              rw [pow_succ]
              ring
      _ = (((-1 : ℝ) ^ v) ^ 2) * (((1 + 1 / (2 : ℝ) ^ v) - τ) ^ 2) := by
            ring
      _ = (radius - τ) ^ 2 := by
            simp [hsign, radius]
  have hcurrent :
      objective (iterate v) = radius ^ 2 := by
    -- The alternating sign disappears after squaring the current iterate.
    rw [objective, iterate_eq_signed_radius]
    calc
      (((-1 : ℝ) ^ v * (1 + 1 / (2 : ℝ) ^ v)) ^ 2)
          = (((-1 : ℝ) ^ v) ^ 2) * ((1 + 1 / (2 : ℝ) ^ v) ^ 2) := by
              ring
      _ = radius ^ 2 := by
            simp [hsign, radius]
  calc
    objective (iterate v + τ • direction v) = (radius - τ) ^ 2 := hnext
    _ < radius ^ 2 := hsq
    _ = objective (iterate v) := hcurrent.symm

/-- The quadratic objective strictly decreases at every prescribed update. -/
theorem objective_iterate_succ_lt (v : ℕ) :
    objective (iterate (v + 1)) < objective (iterate v) := by
  let radius : ℝ := 1 + 1 / (2 : ℝ) ^ v
  let nextRadius : ℝ := 1 + 1 / (2 : ℝ) ^ (v + 1)
  have hradius_pos : 0 < radius := by
    -- Both radii are positive because they are `1` plus a positive correction.
    dsimp [radius]
    positivity
  have hnextRadius_pos : 0 < nextRadius := by
    dsimp [nextRadius]
    positivity
  have hnext_lt : nextRadius < radius := by
    -- The correction term shrinks by a factor of `2` at each step.
    have hpow : 0 < (2 : ℝ) ^ v := by
      positivity
    have hdenom : (2 : ℝ) ^ v < (2 : ℝ) ^ (v + 1) := by
      rw [pow_succ]
      linarith
    have hfrac := one_div_lt_one_div_of_lt hpow hdenom
    dsimp [radius, nextRadius]
    linarith
  have hsign_v : (((-1 : ℝ) ^ v) ^ 2) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hsign_succ : (((-1 : ℝ) ^ (v + 1)) ^ 2) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hcurrent :
      objective (iterate v) = radius ^ 2 := by
    -- Normalize the current objective value to the squared positive radius.
    rw [objective, iterate_eq_signed_radius]
    calc
      (((-1 : ℝ) ^ v * (1 + 1 / (2 : ℝ) ^ v)) ^ 2)
          = (((-1 : ℝ) ^ v) ^ 2) * ((1 + 1 / (2 : ℝ) ^ v) ^ 2) := by
              ring
      _ = radius ^ 2 := by
            simp [hsign_v, radius]
  have hnext :
      objective (iterate (v + 1)) = nextRadius ^ 2 := by
    -- The same normalization removes the sign at the next iterate.
    rw [objective, iterate_eq_signed_radius]
    calc
      (((-1 : ℝ) ^ (v + 1) * (1 + 1 / (2 : ℝ) ^ (v + 1))) ^ 2)
          = (((-1 : ℝ) ^ (v + 1)) ^ 2) * ((1 + 1 / (2 : ℝ) ^ (v + 1)) ^ 2) := by
              ring
      _ = nextRadius ^ 2 := by
            simp [hsign_succ, nextRadius]
  have hsq : nextRadius ^ 2 < radius ^ 2 := by
    -- Squaring preserves the strict inequality because both radii are positive.
    simpa only [pow_two] using mul_self_lt_mul_self hnextRadius_pos.le hnext_lt
  calc
    objective (iterate (v + 1)) = nextRadius ^ 2 := hnext
    _ < radius ^ 2 := hsq
    _ = objective (iterate v) := hcurrent.symm

/-- The absolute value of the iterate at index `v` is its positive radius
`1 + 1 / (2 : ℝ) ^ v`. -/
theorem abs_iterate_eq_radius (v : ℕ) :
    |iterate v| = 1 + 1 / (2 : ℝ) ^ v := by
  have hradius_nonneg : 0 ≤ 1 + 1 / (2 : ℝ) ^ v := by
    -- The radius is nonnegative, so the absolute value only removes the sign.
    have hfrac_nonneg : 0 ≤ 1 / (2 : ℝ) ^ v := by
      positivity
    nlinarith
  calc
    |iterate v| = |(-1 : ℝ) ^ v * (1 + 1 / (2 : ℝ) ^ v)| := by
      rw [iterate_eq_signed_radius]
    _ = |(-1 : ℝ) ^ v| * |1 + 1 / (2 : ℝ) ^ v| := by
          rw [abs_mul]
    _ = 1 * (1 + 1 / (2 : ℝ) ^ v) := by
          rw [abs_of_nonneg hradius_nonneg]
          simp
    _ = 1 + 1 / (2 : ℝ) ^ v := by ring

/-- The iterates stay at distance greater than `1` from zero and hence do not
converge to zero. -/
theorem not_tendsto_zero :
    ¬ Filter.Tendsto iterate Filter.atTop (nhds (0 : ℝ)) := by
  intro hT
  have hEvent : ∀ᶠ n in Filter.atTop, dist (iterate n) 0 < (1 / 2 : ℝ) :=
    Metric.tendsto_nhds.mp hT (1 / 2) (by norm_num)
  rcases Filter.mem_atTop_sets.mp hEvent with ⟨N, hN⟩
  have hdist : dist (iterate N) 0 < (1 / 2 : ℝ) := hN N le_rfl
  -- Every iterate lies outside the ball of radius `1 / 2` around zero.
  rw [Real.dist_eq, sub_zero, abs_iterate_eq_radius] at hdist
  have hfrac_pos : 0 < 1 / (2 : ℝ) ^ N := by
    positivity
  linarith

end AlternatingDescent
end LineSearch
