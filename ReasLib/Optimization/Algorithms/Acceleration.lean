/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ReasLib.Optimization.ConditionNumber

/-!
# Parameters for accelerated first-order methods

The fixed V-FISTA momentum coefficient is expressed in terms of the condition
number formed from the smoothness and strong convexity constants. The explicit
weights `2 / (k + 2)` start at one, lie in the positive unit interval, satisfy
the estimate-sequence recurrence, and tend to zero.

The FISTA comparison sequence `(k + 2) / 2` also satisfies a quadratic recursion
inequality used to bound the momentum sequence.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

public section
noncomputable section
open Filter Topology

/-- The fixed V-FISTA momentum coefficient
`(√κ - 1) / (√κ + 1)` determined by a positive smoothness constant `Lf`
and strong-convexity modulus `σ`. -/
@[expose] def vfista_momentum (Lf σ : PosReal) : ℝ :=
  let κ := κ(PosReal.toNNReal Lf, σ)
  (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

/-- Expanding the fixed V-FISTA momentum coefficient yields the quotient
`(√(Lf / σ) - 1) / (√(Lf / σ) + 1)`. -/
@[simp] theorem vfista_momentum_eq (Lf σ : PosReal) :
    vfista_momentum Lf σ =
      (Real.sqrt ((Lf : ℝ) / (σ : ℝ)) - 1) /
        (Real.sqrt ((Lf : ℝ) / (σ : ℝ)) + 1) := by
  simp [vfista_momentum, condition_number_eq, PosReal.coe_toNNReal]

/-- The classical explicit acceleration weight, indexed from zero. -/
@[expose] def accelerationWeight (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

/-- The acceleration weight at index zero is one. -/
@[simp] theorem accelerationWeight_zero : accelerationWeight 0 = 1 := by
  norm_num [accelerationWeight]

/-- The acceleration weight is strictly positive at every natural index. -/
theorem accelerationWeight_pos (k : ℕ) : 0 < accelerationWeight k := by
  unfold accelerationWeight
  positivity

/-- The acceleration weight is at most one at every natural index. -/
theorem accelerationWeight_le_one (k : ℕ) : accelerationWeight k ≤ 1 := by
  unfold accelerationWeight
  apply (div_le_one₀ (by positivity)).mpr
  have h := Nat.cast_nonneg (α := ℝ) k
  linarith

/-- The explicit weights satisfy the estimate-sequence recurrence. -/
theorem accelerationWeight_recurrence (k : ℕ) :
    (1 - accelerationWeight (k+1)) / accelerationWeight (k+1)^2 ≤
      1 / accelerationWeight k^2 := by
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
  simp only [accelerationWeight, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg ((k : ℝ) + 2)]

/-- The acceleration weights tend to zero as the natural index tends to infinity. -/
theorem accelerationWeight_tendsto_zero : Tendsto accelerationWeight atTop (𝓝 0) := by
  have hn : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 2)
  exact hn.const_div_atTop 2

/-- The explicit affine comparison sequence `k ↦ ((k : ℝ) + 2) / 2` used in the FISTA rate
argument. -/
@[expose] def fista_affine_comparison : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) / 2

/-- The explicit formula for `fista_affine_comparison`. -/
@[simp] theorem fista_affine_comparison_apply (k : ℕ) :
    fista_affine_comparison k = ((k : ℝ) + 2) / 2 := by
  -- Unfold the affine comparison sequence to expose its closed form.
  rfl

/-- The affine comparison sequence dominates its displayed affine lower bound,
with equality at every natural index. -/
theorem fista_affine_comparison_lower_bound (k : ℕ) :
    ((k : ℝ) + 2) / 2 ≤ fista_affine_comparison k := by
  -- Rewrite the sequence value to its explicit formula; the claimed lower bound is equality.
  simpa only [fista_affine_comparison_apply] using
    (le_rfl : ((k : ℝ) + 2) / 2 ≤ ((k : ℝ) + 2) / 2)

/-- The affine comparison sequence satisfies the quadratic recursion inequality
used in the FISTA `O(1 / k^2)` estimate. -/
theorem fista_affine_comparison_quadratic_recursion_bound (k : ℕ) :
    fista_affine_comparison (k + 1) ^ (2 : ℕ) - fista_affine_comparison (k + 1) ≤
      fista_affine_comparison k ^ (2 : ℕ) := by
  -- Rewrite the recursive term as the previous affine value plus `1 / 2`.
  have stepIdentity :
      fista_affine_comparison (k + 1) ^ (2 : ℕ) - fista_affine_comparison (k + 1) =
        fista_affine_comparison k ^ (2 : ℕ) - (1 / 4 : ℝ) := by
    -- Both sides are explicit quadratic polynomials in `k`, so `ring` closes the identity.
    rw [fista_affine_comparison_apply, fista_affine_comparison_apply]
    norm_num
    ring
  -- After the identity, the goal is the obvious fact that subtracting `1 / 4` decreases a real.
  rw [stepIdentity]
  linarith
