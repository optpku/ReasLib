module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Defs

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

-- Measurability of every evaluation on a measurable set gives measurability into measures.
private theorem measurable_poissonMeasureFamily : Measurable (fun x : ℝ≥0 ↦ poissonMeasure x) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [poissonMeasure, Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul]
  refine Measurable.tsum fun n ↦ ?_
  have hweight :
      Measurable (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(x : ℝ)) * (x : ℝ) ^ n / n.factorial)) := by
    fun_prop
  exact hweight.mul_const (Measure.dirac n s)

/-- The Poisson laws with nonnegative real rates define a kernel from `ℝ≥0` to `ℕ`. -/
noncomputable def poissonMeasureKernel : Kernel ℝ≥0 ℕ :=
  ⟨poissonMeasure, measurable_poissonMeasureFamily⟩

/-- The Poisson kernel at `x` is the Poisson measure with parameter `x`. -/
@[simp]
theorem poissonMeasureKernel_apply (x : ℝ≥0) :
    poissonMeasureKernel x = poissonMeasure x := by
  simp [poissonMeasureKernel]

/-- The Poisson kernel is Markov because the Poisson measure at each rate is a probability
measure. -/
instance poissonMeasureKernel_isMarkovKernel : IsMarkovKernel poissonMeasureKernel := by
  refine ⟨fun x ↦ ?_⟩
  rw [poissonMeasureKernel_apply]
  infer_instance

end ProbabilityTheory
