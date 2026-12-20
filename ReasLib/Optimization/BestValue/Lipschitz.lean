/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import ReasLib.Optimization.BestValue

/-!
# Lipschitz bounds for best sampled values

The minimum objective value through a given index is at most the
objective value of the last sample. If that sample and a reference
point lie in a set where the objective is `M`-Lipschitz and have
distance at most `D`, the best value minus the reference value is at
most `M * D`.
-/

public section

/-- For an `M`-Lipschitz objective on `s`, the minimum objective value through index `m`
minus `f y` is at most `M * D` when the sample `x m` and the reference point `y` belong
to `s` and their distance is at most `D`. -/
theorem best_achieved_function_value_sub_le_mul_of_dist_le
    {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) (x : ℕ → E) (m : ℕ)
    {s : Set E} {y : E} {M : NNReal} {D : ℝ}
    (hf : LipschitzOnWith M f s) (hx : x m ∈ s) (hy : y ∈ s)
    (hdist : dist (x m) y ≤ D) :
    best_achieved_function_value f x m - f y ≤ (M : ℝ) * D := by
  calc
    best_achieved_function_value f x m - f y ≤ f (x m) - f y :=
      sub_le_sub_right (best_achieved_function_value_le_current f x m) _
    _ ≤ (M : ℝ) * dist (x m) y :=
      sub_le_iff_le_add'.2 (hf.le_add_mul hx hy)
    _ ≤ (M : ℝ) * D :=
      mul_le_mul_of_nonneg_left hdist M.2

end
