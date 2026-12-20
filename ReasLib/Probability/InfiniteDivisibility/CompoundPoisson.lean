/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.CompoundPoisson
import ReasLib.Probability.InfiniteDivisibility.PowerLimits
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Compound Poisson approximation of infinitely divisible laws

A probability law on the real line is infinitely divisible exactly when it
is a weak limit of compound Poisson laws with finite jump measures on the
punctured real line. The approximation uses convolution roots and
convergence of characteristic functions. An atom at zero can be removed
from the jump measure without changing the compound Poisson law. The
converse uses closure of infinite divisibility under weak limits.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

/-- An infinitely divisible probability law on the real line is the weak limit of compound
Poisson laws whose finite intensities are pushed forward from the punctured real line. -/
theorem IsInfinitelyDivisible.exists_compoundPoissonApproximation
    {μ : ProbabilityMeasure ℝ} (hμ : ProbabilityMeasure.IsInfinitelyDivisible μ) :
    ∃ νs : ℕ → FiniteMeasure {x : ℝ // x ≠ 0},
      Tendsto (fun n ↦ compoundPoissonMeasure ((νs n).map Subtype.val : Measure ℝ))
        atTop (𝓝 μ) := by
  classical
  have hchar0 : ContinuousAt (charFun (μ : Measure ℝ)) 0 := by
    exact (isCFP_charFun μ).continuous.continuousAt
  rcases
      (isInfinitelyDivisibleCFP_iff_exists_charFun_pow_tendsto hchar0).1
        (ProbabilityMeasure.charFun_isInfinitelyDivisible hμ) with
    ⟨φsP, hφsP, hpowP⟩
  rcases exists_nat_cfp_power_approximation hφsP hpowP with ⟨φs, hφs, hpow⟩
  rcases
      (cfp_power_limit_iff_linearized_limit (φs := φs) (hφs := hφs)).1
        ⟨charFun (μ : Measure ℝ), hpow, hchar0⟩ with
    ⟨ψ, hlin, _⟩
  have hchar_eq :
      charFun (μ : Measure ℝ) = fun t : ℝ ↦ Complex.exp (ψ t) :=
    cfp_power_limit_eq_cexp_linearized_limit
      (φs := φs)
      (φ := charFun (μ : Measure ℝ))
      (ψ := ψ)
      (hφs := hφs)
      (hpow := hpow)
      (hφ0 := hchar0)
      (hlin := hlin)
  let rootLaw : ℕ → ProbabilityMeasure ℝ := fun n ↦ Classical.choose (hφs n)
  have hrootLawChar : ∀ n : ℕ, charFun (rootLaw n : Measure ℝ) = φs n := by
    intro n
    exact Classical.choose_spec (hφs n)
  let fullIntensity : ℕ → FiniteMeasure ℝ := fun n ↦
    (n : NNReal) • (rootLaw n).toFiniteMeasure
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    compoundPoissonMeasure (fullIntensity n : Measure ℝ)
  have hμs_char :
      ∀ t : ℝ,
        Tendsto (fun n : ℕ ↦ charFun (μs n : Measure ℝ) t) atTop
          (𝓝 (charFun (μ : Measure ℝ) t)) := by
    intro t
    have htarget : charFun (μ : Measure ℝ) t = Complex.exp (ψ t) := by
      exact congrArg (fun f : ℝ → ℂ ↦ f t) hchar_eq
    have hrewrite :
        (fun n : ℕ ↦ charFun (μs n : Measure ℝ) t) =
          fun n : ℕ ↦ Complex.exp ((n : ℂ) * (φs n t - 1)) := by
      funext n
      calc
        charFun (μs n : Measure ℝ) t
            = Complex.exp ((n : ℂ) * (charFun (rootLaw n : Measure ℝ) t - 1)) := by
                simpa [μs, fullIntensity] using
                  charFun_compoundPoissonMeasure_nat_smul_probability (rootLaw n) n t
        _ = Complex.exp ((n : ℂ) * (φs n t - 1)) := by rw [hrootLawChar n]
    rw [hrewrite, htarget]
    -- Exponentiating the linearized limit gives the required characteristic function limit.
    exact Complex.continuous_exp.continuousAt.tendsto.comp (hlin t)
  have hμs : Tendsto μs atTop (𝓝 μ) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 hμs_char
  let νs : ℕ → FiniteMeasure {x : ℝ // x ≠ 0} := fun n ↦ (fullIntensity n).restrictNeZero
  refine ⟨νs, ?_⟩
  -- Deleting the zero atom from each intensity leaves its compound Poisson law unchanged.
  refine Tendsto.congr' ?_ hμs
  exact Filter.Eventually.of_forall fun n ↦ by
    exact (compoundPoissonMeasure_map_restrictNeZero (fullIntensity n)).symm

/-- A weak limit of compound Poisson laws with finite intensities pushed forward
from the punctured real line is infinitely divisible. -/
theorem isInfinitelyDivisible_of_compoundPoissonApproximation
    {μ : ProbabilityMeasure ℝ}
    (hμ :
      ∃ νs : ℕ → FiniteMeasure {x : ℝ // x ≠ 0},
        Tendsto (fun n ↦ compoundPoissonMeasure ((νs n).map Subtype.val : Measure ℝ))
          atTop (𝓝 μ)) :
    IsInfinitelyDivisible μ := by
  obtain ⟨νs, hνs⟩ := hμ
  exact isInfinitelyDivisible_of_tendsto
    (fun n ↦ compoundPoissonMeasure_infinitelyDivisible ((νs n).map Subtype.val : Measure ℝ))
    hνs

/-- A real probability law is infinitely divisible if and only if it is the weak limit of a
sequence of compound Poisson laws with finite jump measures on the punctured real line,
pushed forward along the subtype inclusion. -/
theorem isInfinitelyDivisible_iff_compoundPoissonApproximation
    (μ : ProbabilityMeasure ℝ) :
    IsInfinitelyDivisible μ ↔
      ∃ νs : ℕ → FiniteMeasure {x : ℝ // x ≠ 0},
        Tendsto (fun n ↦ compoundPoissonMeasure ((νs n).map Subtype.val : Measure ℝ))
          atTop (𝓝 μ) :=
  ⟨fun hμ ↦ hμ.exists_compoundPoissonApproximation,
    isInfinitelyDivisible_of_compoundPoissonApproximation⟩

end MeasureTheory.ProbabilityMeasure
