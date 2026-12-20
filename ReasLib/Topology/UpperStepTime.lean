/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Upper grid approximations of nonnegative time

For a nonnegative time `t`, `MeasureTheory.upperStepIndex n t` is the ceiling of
`t * (n + 1)`. Dividing that index by `n + 1` gives `MeasureTheory.upperStepTime n t`,
the first point at or above `t` on the grid of mesh `1 / (n + 1)`.
`MeasureTheory.upperStepTimeOn` caps this approximation at a specified horizon.

The uncapped approximation lies between `t` and `t + 1 / (n + 1)`, so it converges
to `t` from above as `n` tends to infinity.
-/

@[expose] public section

open Filter
open scoped NNReal Topology

noncomputable section

namespace MeasureTheory

/-- The index of the first grid point at or above `t` on the grid of mesh `1 / (n + 1)`. -/
def upperStepIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  ⌈t * (n + 1 : ℝ≥0)⌉₊

/-- The first time at or above `t` on the grid of mesh `1 / (n + 1)`. -/
def upperStepTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((upperStepIndex n t : ℕ) : ℝ≥0) / (n + 1)

/-- The upper grid approximation truncated at the horizon `T`. -/
def upperStepTimeOn (T : ℝ≥0) (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  min (upperStepTime n t) T

/-- The upper grid approximation stays to the right of `t`. -/
lemma self_le_upperStepTime (n : ℕ) (t : ℝ≥0) : t ≤ upperStepTime n t := by
  -- Multiply by the positive denominator to compare with the defining ceiling inequality.
  have hceil : t * (n + 1 : ℝ≥0) ≤ (upperStepIndex n t : ℕ) := by
    simpa [upperStepIndex] using Nat.le_ceil (t * (n + 1 : ℝ≥0))
  rw [upperStepTime]
  rw [le_div_iff₀]
  · simpa [mul_assoc] using hceil
  · exact Nat.cast_add_one_pos n

/-- The upper grid approximation overshoots by at most
`1 / (n + 1)`. -/
lemma upperStepTime_le_add_inv (n : ℕ) (t : ℝ≥0) :
    upperStepTime n t ≤ t + 1 / (n + 1 : ℝ≥0) := by
  -- The defining ceiling is at most one unit above `t * (n + 1)`.
  have hceil : (upperStepIndex n t : ℕ) ≤ t * (n + 1 : ℝ≥0) + 1 := by
    simpa [upperStepIndex] using
      (Nat.ceil_lt_add_one (show 0 ≤ t * (n + 1 : ℝ≥0) by positivity)).le
  rw [upperStepTime]
  rw [div_le_iff₀]
  · refine hceil.trans ?_
    rw [add_mul, div_eq_mul_inv, one_mul, inv_mul_cancel₀]
    exact Nat.cast_add_one_ne_zero n
  · exact Nat.cast_add_one_pos n

/-- The upper grid approximations converge from above to `t`. -/
lemma tendsto_upperStepTime (t : ℝ≥0) :
    Tendsto (fun n ↦ upperStepTime n t) atTop (𝓝 t) := by
  -- Squeeze the approximants between the constant sequence `t` and the explicit error bound.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun n ↦ upperStepTime n t)
    (g := fun _ : ℕ ↦ t)
    (h := fun n ↦ t + 1 / (n + 1 : ℝ≥0))
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ t) atTop (𝓝 t)) ?_ ?_ ?_
  · simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ t) atTop (𝓝 t)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
          (fun n : ℕ ↦ (1 : ℝ≥0) / (n + 1 : ℝ≥0)) atTop (𝓝 0))
  · exact Filter.Eventually.of_forall fun n ↦ self_le_upperStepTime n t
  · exact Filter.Eventually.of_forall fun n ↦ upperStepTime_le_add_inv n t

end MeasureTheory
