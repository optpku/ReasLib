module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import ReasLib.Optimization.BestValue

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
