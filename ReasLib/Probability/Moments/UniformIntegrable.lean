module

public import ReasLib.MeasureTheory.Function.UniformIntegrable
public import ReasLib.Probability.Moments.Variance

import ReasLib.MeasureTheory.Function.L2
import Mathlib.Tactic.NormNum

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v}
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A family of almost everywhere strongly measurable real random variables on a probability
space is uniformly integrable if their absolute expectations and extended variances have
separate uniform finite bounds. Both bounds are given by nonnegative reals. -/
theorem uniformIntegrable_of_bounded_expectation_and_evariance
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, AEStronglyMeasurable (X i) P)
    (h_mean_bdd : ∃ C : NNReal, ∀ i, |P[X i]| ≤ (C : ℝ))
    (h_evar_bdd : ∃ C : NNReal, ∀ i, eVar[X i; P] ≤ (C : ENNReal)) :
    UniformIntegrable X 1 P := by
  obtain ⟨Cm, hCm⟩ := h_mean_bdd
  obtain ⟨Cv, hCv⟩ := h_evar_bdd
  let M : ℝ := (Cm : ℝ) ^ 2 + (Cv : ℝ)
  let C : NNReal := ⟨Real.sqrt M, Real.sqrt_nonneg M⟩
  have hLp : ∀ i, MemLp (X i) 2 P := fun i ↦
    memLp_two_of_evariance_le (hX_meas i) (hCv i)
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  refine uniformIntegrable_of_bounded_memLp_family_of_one_lt P
    (show (1 : ℝ) < 2 by norm_num) (by simpa only [htwo] using hLp) ⟨C, ?_⟩
  intro i
  rw [htwo]
  calc
    eLpNorm (X i) 2 P ≤ ENNReal.ofReal (Real.sqrt M) :=
      eLpNorm_two_le_of_integral_sq_le P (hLp i)
        (integral_sq_le_sq_mean_bound_add_evariance_bound (hX_meas i) (hCm i) (hCv i))
    _ = (C : ENNReal) := ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg M)

end ProbabilityTheory
