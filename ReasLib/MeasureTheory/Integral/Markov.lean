module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

public section

open scoped ENNReal NNReal

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Markov's inequality for a monotone nonnegative transform of the absolute value of a
measurable real-valued function `X`. If `f ε` is positive, the measure of the absolute-value tail
at `ε` is at most the nonnegative Lebesgue integral of `f ∘ |X|` divided by `f ε`.

Apply Markov's inequality to the transformed function, which is at least `f ε` on the tail
by monotonicity. -/
theorem meas_nnnorm_ge_le_lintegral_div_of_monotone
    (μ : Measure Ω) (X : Ω → ℝ) (f : ℝ≥0 → ℝ≥0) (ε : ℝ≥0)
    (hX : Measurable X) (hf : Monotone f) (hfε : 0 < f ε) :
    μ {ω | ε ≤ ‖X ω‖₊} ≤ (∫⁻ ω, (f ‖X ω‖₊ : ℝ≥0∞) ∂μ) / f ε := by
  calc
    μ {ω | ε ≤ ‖X ω‖₊} ≤ μ {ω | (f ε : ℝ≥0∞) ≤ (f ‖X ω‖₊ : ℝ≥0∞)} :=
      measure_mono fun ω hω ↦ ENNReal.coe_le_coe.mpr (hf hω)
    _ ≤ (∫⁻ ω, (f ‖X ω‖₊ : ℝ≥0∞) ∂μ) / f ε :=
      meas_ge_le_lintegral_div
        (hf.measurable.comp hX.nnnorm).coe_nnreal_ennreal.aemeasurable
        (ENNReal.coe_ne_zero.mpr hfε.ne') ENNReal.coe_ne_top

/-- The second-moment bound for a measurable real-valued function `X` at a positive threshold
`ε`. The measure of the absolute-value tail is at most the nonnegative Lebesgue integral of
`X ^ 2` divided by `ε ^ 2`.

This is the monotone-transform bound for the square function, with the integrand expressed
using `ENNReal.ofReal`. -/
theorem meas_abs_ge_le_lintegral_sq_div_sq
    (μ : Measure Ω) (X : Ω → ℝ) (ε : ℝ) (hX : Measurable X) (hε : 0 < ε) :
    μ {ω | ε ≤ |X ω|} ≤
      (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ) / ENNReal.ofReal (ε ^ 2) := by
  have hεNN : 0 < (Real.toNNReal ε : ℝ≥0) := Real.toNNReal_pos.mpr hε
  have hmain :=
    meas_nnnorm_ge_le_lintegral_div_of_monotone μ X (fun x ↦ x ^ 2) (Real.toNNReal ε) hX
      (fun ⦃a b⦄ hab ↦ pow_le_pow_left₀ a.2 hab 2) (sq_pos_of_pos hεNN)
  calc
    μ {ω | ε ≤ |X ω|} = μ {ω | (Real.toNNReal ε : ℝ≥0) ≤ ‖X ω‖₊} := by
      congr with ω
      rw [Real.toNNReal_le_iff_le_coe, coe_nnnorm, Real.norm_eq_abs]
    _ ≤ (∫⁻ ω, ((‖X ω‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ∂μ) / (Real.toNNReal ε ^ 2 : ℝ≥0) :=
      hmain
    _ = (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ) / ENNReal.ofReal (ε ^ 2) := by
      congr 1
      · congr with ω
        rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg (X ω))]
        exact congrArg (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) <| by
          apply NNReal.coe_inj.mp
          simp [NNReal.coe_pow, Real.norm_eq_abs, sq_abs]
      · rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg ε)]
        exact congrArg (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) <| by
          apply NNReal.coe_inj.mp
          simp [NNReal.coe_pow, Real.toNNReal_of_nonneg hε.le]

end MeasureTheory
