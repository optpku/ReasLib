/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.ConvolutionSemigroup
public import ReasLib.Probability.InfiniteDivisibility.CharacteristicFunction
import ReasLib.Probability.InfiniteDivisibility.PowerLimits

/-!
# Convolution semigroups from infinitely divisible laws

Every infinitely divisible probability law on the real line occurs at time one
in a convolution semigroup indexed by nonnegative real numbers. The construction
uses a continuous exponent obtained from convolution roots. At each time the
characteristic function is the exponential of that exponent multiplied by time,
so convolution corresponds to addition of times.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Every infinitely divisible probability law on `ℝ` is the time-one marginal of a
convolution semigroup indexed by nonnegative real times. -/
theorem exists_convolutionSemigroup_unitTime
    {μ : ProbabilityMeasure ℝ} (hμ : IsInfinitelyDivisible μ) :
    ∃ ν : NNReal → ProbabilityMeasure ℝ,
      IsConvolutionSemigroup ν ∧ ν 1 = μ := by
  classical
  let ρ : ℕ → ProbabilityMeasure ℝ := fun n ↦
    if n = 0 then diracProba 0 else Classical.choose (hμ.exists_root n.toPNat')
  have hρpow : ∀ᶠ n : ℕ in atTop, ρ n ^ n = μ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [ρ, ite_eq_right hn.ne', PNat.toPNat'_coe hn] using
      Classical.choose_spec (hμ.exists_root n.toPNat')
  have hφs : ∀ n : ℕ, IsCFP (charFun (ρ n : Measure ℝ)) :=
    fun n ↦ isCFP_charFun (ρ n)
  have hpow := tendsto_charFun_pow_of_eventually_pow_eq hρpow
  have hφ0 : ContinuousAt (charFun (μ : Measure ℝ)) 0 :=
    (isCFP_charFun μ).continuous.continuousAt
  obtain ⟨ψ, hlin, hψ0⟩ :=
    (cfp_power_limit_iff_linearized_limit hφs).mp ⟨charFun (μ : Measure ℝ), hpow, hφ0⟩
  have hμchar := cfp_power_limit_eq_cexp_linearized_limit hφs hpow hφ0 hlin
  have hscaled (t : NNReal) (ht : t ≠ 0) :
      ∃ η : ProbabilityMeasure ℝ,
        charFun (η : Measure ℝ) = fun x ↦ Complex.exp (((t : ℝ) : ℂ) * ψ x) :=
    isCFP_exp_smul_of_linearized_limit hφs hlin hψ0
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))
  -- At positive times, choose a law with the scaled exponent as its Fourier exponent.
  let ν : NNReal → ProbabilityMeasure ℝ := fun t ↦
    if ht : t = 0 then diracProba 0 else Classical.choose (hscaled t ht)
  have hνchar (t : NNReal) :
      charFun (ν t : Measure ℝ) = fun x ↦ Complex.exp (((t : ℝ) : ℂ) * ψ x) := by
    by_cases ht : t = 0
    · subst t
      funext x
      simp [ν, MeasureTheory.diracProba, MeasureTheory.charFun_dirac]
    · simpa only [ν, dite_eq_right ht] using Classical.choose_spec (hscaled t ht)
  refine ⟨ν, ⟨?_⟩, ?_⟩
  · intro s t
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFun
    funext x
    simp only [toMeasure_mul, charFun_conv, hνchar, NNReal.coe_add, Complex.ofReal_add,
      add_mul, Complex.exp_add]
  · apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFun
    rw [hνchar, hμchar]
    simp

end MeasureTheory.ProbabilityMeasure
