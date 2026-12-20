/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.CharacteristicFunction.QuadraticBound
public import ReasLib.Probability.RandomVariableArray

/-!
# Characteristic-function bounds for random-variable arrays

For a centered real random-variable array whose variances sum to one in each
row, the sum of the distances of the entry characteristic functions from
one is at most `t ^ 2 / 2` at frequency `t`. The proof sums the
single-variable quadratic bounds, each weighted by the variance of its
entry.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace RealRandomVariableArray

/-- For a centered, normed real random-variable array on a probability space, the sum
of the norms of the entry characteristic functions minus one in any row is at most
`t² / 2` at each real frequency `t`. -/
theorem sum_norm_charFun_sub_one_le
    {Ω : Type*} [MeasurableSpace Ω] (A : RealRandomVariableArray Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] [A.IsCentered μ] [A.IsNormed μ] (n : ℕ) (t : ℝ) :
    ∑ i : Fin (A.rowLength n), ‖charFun (μ.map (A n i)) t - 1‖ ≤ t ^ (2 : ℕ) / 2 := by
  -- Sum the quadratic remainder bounds and use that the row variances sum to one.
  calc
    _ ≤ ∑ i : Fin (A.rowLength n), (t ^ (2 : ℕ) / 2) * Var[A n i; μ] :=
      Finset.sum_le_sum fun i _ ↦
        norm_charFun_map_sub_one_le_of_integral_eq_zero
          (IsNormed.memLp_two (A := A) (μ := μ) n i)
          (IsCentered.expectation_eq_zero (A := A) (μ := μ) n i) t
    _ = t ^ (2 : ℕ) / 2 := by
      rw [← Finset.mul_sum, IsNormed.variance_sum_eq_one (A := A) (μ := μ) n, mul_one]

end RealRandomVariableArray
