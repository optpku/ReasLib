/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Markov bounds for absolute-value and distance tails

Applying a monotone nonnegative transform to the absolute value
of a measurable real function bounds its tail measure by the
transformed lower integral divided by the value at the threshold.
The square transform gives the second-moment bound.

For two maps into a pseudometric space, a bound `M` on the lower
integral of the `α`-th power of their extended distance gives
the bound `M / δ ^ α` for the real measure of either the strict
or the weak distance tail at `δ > 0`, with `α > 0`.
-/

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

private theorem measureReal_le_of_lintegral_edist_rpow_le
    {E : Type*} [PseudoMetricSpace E] {μ : Measure Ω}
    {Y Z : Ω → E} {α δ M : ℝ} {s : Set Ω}
    (hα : 0 < α) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hmeas : AEMeasurable (fun ω ↦ edist (Y ω) (Z ω) ^ α) μ)
    (hlintegral : ∫⁻ ω, edist (Y ω) (Z ω) ^ α ∂μ ≤ ENNReal.ofReal M)
    (hs : ∀ ω ∈ s, δ ≤ dist (Y ω) (Z ω)) :
    μ.real s ≤ M / δ ^ α := by
  have hδpow : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  have hsubset : s ⊆ {ω | ENNReal.ofReal (δ ^ α) ≤ edist (Y ω) (Z ω) ^ α} := by
    intro ω hω
    have hpow := Real.rpow_le_rpow hδ.le (hs ω hω) hα.le
    simpa only [Set.mem_ofPred_eq, edist_dist,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le] using ENNReal.ofReal_le_ofReal hpow
  -- Bound the extended mass before converting it to a real-valued mass.
  have hmass : μ s ≤ ENNReal.ofReal (M / δ ^ α) := calc
    μ s ≤ μ {ω | ENNReal.ofReal (δ ^ α) ≤ edist (Y ω) (Z ω) ^ α} :=
      measure_mono hsubset
    _ ≤ (∫⁻ ω, edist (Y ω) (Z ω) ^ α ∂μ) / ENNReal.ofReal (δ ^ α) :=
      meas_ge_le_lintegral_div hmeas (ENNReal.ofReal_pos.mpr hδpow).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal M / ENNReal.ofReal (δ ^ α) :=
      ENNReal.div_le_div_right hlintegral _
    _ = ENNReal.ofReal (M / δ ^ α) := (ENNReal.ofReal_div_of_pos hδpow).symm
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hM hδpow.le) hmass

/-- Markov's inequality for the weak distance tail of two maps into a pseudometric space.
If the a.e. measurable `α`-th power of their extended distance has lower integral at most a
nonnegative real majorant `M`, the real mass of the tail at `δ > 0` is at most `M / δ ^ α`
for `α > 0`. -/
theorem measureReal_dist_ge_le_of_lintegral_edist_rpow_le
    {E : Type*} [PseudoMetricSpace E] {μ : Measure Ω}
    {Y Z : Ω → E} {α δ M : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hmeas : AEMeasurable (fun ω ↦ edist (Y ω) (Z ω) ^ α) μ)
    (hlintegral : ∫⁻ ω, edist (Y ω) (Z ω) ^ α ∂μ ≤ ENNReal.ofReal M) :
    μ.real {ω | δ ≤ dist (Y ω) (Z ω)} ≤ M / δ ^ α :=
  measureReal_le_of_lintegral_edist_rpow_le hα hδ hM hmeas hlintegral (fun _ hω ↦ hω)

/-- Markov's inequality for the strict distance tail of two maps into a pseudometric space.
For positive exponent `α` and threshold `δ`, an a.e. measurable powered extended distance with
lower integral bounded by a nonnegative real `M` gives the real tail bound `M / δ ^ α`. -/
theorem measureReal_dist_gt_le_of_lintegral_edist_rpow_le
    {E : Type*} [PseudoMetricSpace E] {μ : Measure Ω}
    {Y Z : Ω → E} {α δ M : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hmeas : AEMeasurable (fun ω ↦ edist (Y ω) (Z ω) ^ α) μ)
    (hlintegral : ∫⁻ ω, edist (Y ω) (Z ω) ^ α ∂μ ≤ ENNReal.ofReal M) :
    μ.real {ω | δ < dist (Y ω) (Z ω)} ≤ M / δ ^ α :=
  measureReal_le_of_lintegral_edist_rpow_le hα hδ hM hmeas hlintegral
    (fun ω hω ↦ (show δ < dist (Y ω) (Z ω) from hω).le)

end MeasureTheory
