module

public import ReasLib.MeasureTheory.Measure.CharacteristicFunction.QuadraticBound
public import ReasLib.Probability.RandomVariableArray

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
