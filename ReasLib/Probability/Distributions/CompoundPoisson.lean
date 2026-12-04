/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import ReasLib.Probability.InfiniteDivisibility
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-!
# Compound Poisson measures

A finite intensity measure on the real line defines a compound Poisson
probability measure by a weighted sum of its convolution powers. Its
characteristic function at `t` is the exponential of the intensity integral
of `exp (i t x) - 1`. Removing intensity mass at zero leaves this law unchanged.

Adding intensities corresponds to convolving their laws. Dividing the intensity
by a positive integer therefore gives a convolution root, proving infinite
divisibility.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

public section

open scoped ENNReal MeasureTheory

namespace MeasureTheory

/-- The sum of the additive convolution powers of ν, weighted by
exp (-ν.real Set.univ) / n! at order n. -/
private noncomputable def compoundPoissonMeasureData (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measure ℝ :=
  Measure.sum fun n ↦
    ENNReal.ofReal (Real.exp (-ν.real Set.univ) / n.factorial) •
      Measure.convPow ν n

/-- The characteristic function of the `n`-fold convolution power is
the `n`th power of the characteristic function of the base measure. -/
private theorem charFun_convPow_real
    (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) (t : ℝ) :
    charFun (Measure.convPow ν n) t = charFun ν t ^ n := by
  induction n with
  | zero =>
      -- Proof comment: the zeroth convolution power is `δ₀`, whose characteristic function is `1`.
      simp [MeasureTheory.charFun_dirac]
  | succ n ih =>
      -- Proof comment: the successor convolution power adds one more convolution factor, so the
      -- characteristic function picks up one more multiplicative factor `charFun ν t`.
      rw [Measure.convPow_succ, MeasureTheory.charFun_conv, ih, pow_succ]

/-- The total mass of the `n`th convolution power is `ν(ℝ)^n`. -/
private theorem convPow_real_univ
    (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    (Measure.convPow ν n).real Set.univ = ν.real Set.univ ^ n := by
  -- Proof comment: evaluate the characteristic-function identity at `t = 0`, where `charFun`
  -- records the total mass of a finite measure.
  apply Complex.ofReal_injective
  simpa using charFun_convPow_real ν n 0

/-- The total mass of the `n`th convolution power, viewed as an
`ℝ≥0∞` value, is `ENNReal.ofReal (ν(ℝ)^n)`. -/
private theorem convPow_univ
    (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    Measure.convPow ν n Set.univ =
      ENNReal.ofReal (ν.real Set.univ ^ n) := by
  rw [← MeasureTheory.ofReal_measureReal (μ := Measure.convPow ν n) (s := Set.univ),
    convPow_real_univ]

-- Proof sketch: compute the total mass of each term using the convolution-power recursion, then
-- identify the resulting scalar series with the exponential series of total mass `ν(ℝ)`.
/-- The Poisson-weighted convolution series of a finite measure has total mass one. -/
private theorem isProbabilityMeasure_compoundPoissonMeasureData
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (compoundPoissonMeasureData ν) := by
  let r : NNReal := Real.toNNReal (ν.real Set.univ)
  have hν_nonneg : 0 ≤ ν.real Set.univ := by positivity
  have hr : ((r : NNReal) : ℝ) = ν.real Set.univ := by
    -- Proof comment: normalize the Poisson rate once so later coefficient rewrites stay in one
    -- scalar spelling world.
    simp [r, hν_nonneg]
  -- Proof comment: the mass of the raw series is the Poisson pmf sum with rate `ν(ℝ)`.
  rw [MeasureTheory.isProbabilityMeasure_iff]
  rw [compoundPoissonMeasureData, Measure.sum_apply _ MeasurableSet.univ]
  have hterm :
      (fun n ↦
        (ENNReal.ofReal (Real.exp (-ν.real Set.univ) / n.factorial) •
            Measure.convPow ν n) Set.univ) =
        fun n ↦ ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) := by
    funext n
    rw [Measure.smul_apply, smul_eq_mul, convPow_univ]
    rw [← ENNReal.ofReal_mul]
    · congr 1
      rw [hr]
      ring
    · positivity
  have hsum := ProbabilityTheory.hasSum_one_poissonMeasure r
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

/-- The compound Poisson distribution with finite intensity measure `ν` is the
probability law on `ℝ` given by the Poisson-weighted series
`e^{-ν(ℝ)} \sum_{n=0}^\infty ν^{*n} / n!`. -/
noncomputable def compoundPoissonMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ProbabilityMeasure ℝ :=
  ⟨compoundPoissonMeasureData ν, isProbabilityMeasure_compoundPoissonMeasureData ν⟩

/-- The compound Poisson measure is the Poisson-weighted sum of the convolution powers of its
intensity measure. -/
theorem compoundPoissonMeasure_def (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (compoundPoissonMeasure ν : Measure ℝ) =
      Measure.sum fun n ↦
        ENNReal.ofReal (Real.exp (-ν.real Set.univ) / n.factorial) •
          Measure.convPow ν n := by
  change compoundPoissonMeasureData ν = _
  rfl

/-- A nonnegative real rate, viewed in `ℝ≥0∞`, has the same `n`th
power as `ENNReal.ofReal (r ^ n)`. -/
private theorem ennrealPow_toNNReal_eq_ofReal_pow (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (((Real.toNNReal r : NNReal) : ℝ≥0∞) ^ n) = ENNReal.ofReal (r ^ n) := by
  rw [ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_pow hr]

-- Proof sketch: expand `compoundPoissonMeasure ((Real.toNNReal r) • ν)` with
-- `compoundPoissonMeasure_def`, use the bilinearity of convolution to rewrite the `n`th
-- convolution power of the scaled intensity measure as `r ^ n` times the `n`th convolution power
-- of `ν`, and simplify the total mass of the scaled measure to `r * ν(ℝ)`.
/-- For a nonnegative rate r and a finite jump measure ν, the compound Poisson law with
intensity r.toNNReal • ν is the series of convolution powers of ν with coefficients
exp (-r * ν.real Set.univ) * r ^ n / n!. -/
theorem compoundPoissonMeasure_smul_eq (r : ℝ) (hr : 0 ≤ r) (ν : Measure ℝ)
    [IsFiniteMeasure ν] :
    (compoundPoissonMeasure ((Real.toNNReal r) • ν) : Measure ℝ) =
      Measure.sum fun n ↦
        ENNReal.ofReal (Real.exp (-r * ν.real Set.univ) * r ^ n / n.factorial) •
          Measure.convPow ν n := by
  -- Proof comment: compare both measures on a measurable set, rewrite the scaled convolution
  -- powers setwise, and then collapse the remaining scalar coefficient in `ENNReal`.
  ext s hs
  rw [compoundPoissonMeasure_def, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.smul_apply, smul_eq_mul]
  let c : ℝ≥0∞ := ((Real.toNNReal r : NNReal) : ℝ≥0∞)
  have hpowApply :
      (Measure.convPow (((Real.toNNReal r : NNReal) : ℝ≥0∞) • ν) n) s =
        (c ^ n • Measure.convPow ν n) s := by
    -- Proof comment: rewrite the scaled convolution power before expanding the outer scalar.
    simpa [c] using congrArg (fun μ : Measure ℝ ↦ μ s)
      (Measure.convPow_smul (ν := ν) (c := c) n)
  have hpowApply' :
      (Measure.convPow (r.toNNReal • ν) n) s =
        (c ^ n • Measure.convPow ν n) s := by
    simpa [c] using hpowApply
  rw [hpowApply', Measure.smul_apply, smul_eq_mul]
  have hrate : c ^ n = ENNReal.ofReal (r ^ n) := by
    simpa [c] using ennrealPow_toNNReal_eq_ofReal_pow r hr n
  have hmass : (c • ν).real Set.univ = r * ν.real Set.univ := by
    simp [c, Real.toNNReal_of_nonneg hr]
  have hmass' : (r.toNNReal • ν).real Set.univ = r * ν.real Set.univ := by
    simpa [c] using hmass
  have hcoeff_nonneg : 0 ≤ Real.exp (-(r * ν.real Set.univ)) / n.factorial := by
    positivity
  rw [hmass', hrate, ← mul_assoc, ← ENNReal.ofReal_mul hcoeff_nonneg]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The Fourier kernel `x ↦ exp (t * x * I)` is integrable against
every finite measure on `ℝ`. -/
private theorem integrable_complexExpKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) (μ := μ) := by
  -- Proof comment: the Fourier kernel has constant norm `1`, so a finite measure integrates it.
  refine Integrable.of_bound (by fun_prop) 1 ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    exact le_of_eq (by simpa using (Complex.norm_exp_ofReal_mul_I (t * x)))

/-- The characteristic function of the raw Poisson series is the
Poisson-weighted exponential series in `charFun ν t`. -/
private theorem charFun_compoundPoissonMeasureData_eq_series
    (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    charFun (compoundPoissonMeasureData ν) t =
      Complex.exp (-ν.real Set.univ) * ∑' n, charFun ν t ^ n / n.factorial := by
  have hkernel : Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I))
      (compoundPoissonMeasureData ν) :=
    integrable_complexExpKernel (μ := (compoundPoissonMeasure ν : Measure ℝ)) t
  -- Proof comment: move the characteristic-function integral through the countable measure sum and
  -- rewrite each summand via the convolution-power characteristic function.
  rw [MeasureTheory.charFun_apply_real, compoundPoissonMeasureData]
  rw [integral_sum_measure hkernel]
  trans ∑' n, Complex.exp (-ν.real Set.univ) * (charFun ν t ^ n / n.factorial)
  · refine tsum_congr fun n ↦ ?_
    rw [integral_smul_measure, ← MeasureTheory.charFun_apply_real,
      charFun_convPow_real]
    have hcoeff_nonneg : 0 ≤ Real.exp (-ν.real Set.univ) / n.factorial := by
      positivity
    have hcoeffReal :
        (ENNReal.ofReal (Real.exp (-ν.real Set.univ) / n.factorial)).toReal =
          Real.exp (-ν.real Set.univ) / n.factorial := by
      exact ENNReal.toReal_ofReal hcoeff_nonneg
    have hcoeffComplex :
        (((Real.exp (-ν.real Set.univ) / n.factorial : ℝ) : ℂ)) =
          Complex.exp (-ν.real Set.univ) / n.factorial := by
      rw [Complex.ofReal_div, Complex.ofReal_exp]
      norm_num
    calc
      (((ENNReal.ofReal (Real.exp (-ν.real Set.univ) / n.factorial)).toReal : ℂ) *
          charFun ν t ^ n)
          = ((((Real.exp (-ν.real Set.univ) / n.factorial : ℝ) : ℂ)) * charFun ν t ^ n) := by
              rw [hcoeffReal]
      _ = (Complex.exp (-ν.real Set.univ) / n.factorial) * charFun ν t ^ n := by
            rw [hcoeffComplex]
      _ = Complex.exp (-ν.real Set.univ) * (charFun ν t ^ n / n.factorial) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
  · rw [tsum_mul_left]

-- Proof sketch: expand `compoundPoissonMeasure` as a weighted series, use linearity of the
-- characteristic function on countable measure sums and multiplicativity under convolution, and
-- sum the resulting exponential series.
/-- The characteristic function of the compound Poisson measure is
`exp (∫ (exp (i t x) - 1) dν)`. -/
theorem charFun_compoundPoissonMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    charFun (compoundPoissonMeasure ν : Measure ℝ) t =
      Complex.exp (∫ x, (Complex.exp (t * x * Complex.I) - 1) ∂ν) := by
  have hseriesFormula :
      charFun (compoundPoissonMeasure ν : Measure ℝ) t =
        Complex.exp (-ν.real Set.univ) * ∑' n, charFun ν t ^ n / n.factorial :=
    charFun_compoundPoissonMeasureData_eq_series ν t
  rw [hseriesFormula]
  have hseries : HasSum (fun n ↦ charFun ν t ^ n / n.factorial) (Complex.exp (charFun ν t)) := by
    simpa [Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp (charFun ν t))
  rw [hseries.tsum_eq, ← Complex.exp_add]
  have hsub :
      ∫ x, (Complex.exp (t * x * Complex.I) - 1) ∂ν =
        ∫ x, Complex.exp (t * x * Complex.I) ∂ν - ∫ x, (1 : ℂ) ∂ν :=
    integral_sub (integrable_complexExpKernel (μ := ν) t) (integrable_const (1 : ℂ))
  have hcentered :
      (-ν.real Set.univ : ℂ) + charFun ν t =
        ∫ x, (Complex.exp (t * x * Complex.I) - 1) ∂ν := by
    have hrealOne : (ν.real Set.univ : ℂ) = ν.real Set.univ • (1 : ℂ) := by
      simp
    calc
      (-ν.real Set.univ : ℂ) + charFun ν t
          = charFun ν t - (ν.real Set.univ : ℂ) := by
              simp [sub_eq_add_neg, add_comm]
      _ = charFun ν t - ∫ x, (1 : ℂ) ∂ν := by
            rw [integral_const, hrealOne]
      _ = ∫ x, Complex.exp (t * x * Complex.I) ∂ν - ∫ x, (1 : ℂ) ∂ν := by
            rw [MeasureTheory.charFun_apply_real]
      _ = ∫ x, (Complex.exp (t * x * Complex.I) - 1) ∂ν := by
            rw [← hsub]
  rw [hcentered]

namespace FiniteMeasure

/-- Restrict a finite measure on the real line away from zero and pull the
restriction back to the punctured real line. -/
noncomputable def restrictNeZero (ν : FiniteMeasure ℝ) :
    FiniteMeasure {x : ℝ // x ≠ 0} :=
  (ν.restrict ({0}ᶜ : Set ℝ)).comap Subtype.val

/-- Pushing the punctured restriction forward along the subtype inclusion
recovers the original finite measure restricted away from zero. -/
theorem map_restrictNeZero (ν : FiniteMeasure ℝ) :
    ν.restrictNeZero.map Subtype.val = ν.restrict ({0}ᶜ : Set ℝ) := by
  apply FiniteMeasure.toMeasure_injective
  -- The pushforward of the pullback along the subtype inclusion is a restriction.
  simp only [restrictNeZero, toMeasure_map, toMeasure_comap, restrict_measure_eq]
  calc
    _ = ((ν : Measure ℝ).restrict ({0}ᶜ : Set ℝ)).restrict ({0}ᶜ : Set ℝ) :=
      map_comap_subtype_coe (measurableSet_singleton (0 : ℝ)).compl _
    _ = _ := Measure.restrict_restrict_of_subset Set.Subset.rfl

end FiniteMeasure

/-- Removing the atom at zero from a finite intensity leaves its compound
Poisson law unchanged. The intensity on the punctured real line is pushed
back to the real line along the subtype inclusion. -/
theorem compoundPoissonMeasure_map_restrictNeZero (ν : FiniteMeasure ℝ) :
    compoundPoissonMeasure (ν.restrictNeZero.map Subtype.val : Measure ℝ) =
      compoundPoissonMeasure (ν : Measure ℝ) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext t
  let f : ℝ → ℂ := fun x ↦ Complex.exp (t * x * Complex.I) - 1
  have hfInt : Integrable f (μ := (ν : Measure ℝ)) :=
    (integrable_complexExpKernel (μ := (ν : Measure ℝ)) t).sub (integrable_const (1 : ℂ))
  have hfIntCompl : Integrable f (μ := ((ν : Measure ℝ).restrict ({0}ᶜ : Set ℝ))) :=
    hfInt.mono_measure Measure.restrict_le_self
  have hfIntZero : Integrable f (μ := ((ν : Measure ℝ).restrict ({0} : Set ℝ))) :=
    hfInt.mono_measure Measure.restrict_le_self
  have hsplit :
      ((ν : Measure ℝ).restrict ({0}ᶜ : Set ℝ)) + ((ν : Measure ℝ).restrict ({0} : Set ℝ)) =
        (ν : Measure ℝ) := by
    simpa using
      (Measure.restrict_add_restrict_compl (μ := (ν : Measure ℝ))
        (s := ({0}ᶜ : Set ℝ)) ((measurableSet_singleton (0 : ℝ)).compl))
  have hsingleton :
      ∫ x, f x ∂((ν : Measure ℝ).restrict ({0} : Set ℝ)) = 0 := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac]
    simp [f]
  simp only [charFun_compoundPoissonMeasure, FiniteMeasure.map_restrictNeZero,
    FiniteMeasure.restrict_measure_eq]
  congr 1
  -- Proof comment: the Lévy exponent is unchanged because the integrand vanishes at the deleted
  -- atom.
  calc
    ∫ x, f x ∂((ν : Measure ℝ).restrict ({0}ᶜ : Set ℝ))
        = ∫ x, f x ∂((ν : Measure ℝ).restrict ({0}ᶜ : Set ℝ)) + 0 := by
            rw [add_zero]
    _ = ∫ x, f x ∂((ν : Measure ℝ).restrict ({0}ᶜ : Set ℝ)) +
          ∫ x, f x ∂((ν : Measure ℝ).restrict ({0} : Set ℝ)) := by
            rw [hsingleton]
    _ = ∫ x, f x ∂(((ν : Measure ℝ).restrict ({0}ᶜ : Set ℝ)) +
          ((ν : Measure ℝ).restrict ({0} : Set ℝ))) := by
            symm
            exact integral_add_measure hfIntCompl hfIntZero
    _ = ∫ x, f x ∂(ν : Measure ℝ) := by rw [hsplit]

/-- For a probability jump law `ρ` and a nonnegative real rate `a`, the compound Poisson
law with intensity `Real.toNNReal a` times `ρ` has characteristic function
`exp (a * (charFun ρ t - 1))`. -/
theorem charFun_compoundPoissonMeasure_real_smul_probability
    (ρ : ProbabilityMeasure ℝ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    charFun (compoundPoissonMeasure ((Real.toNNReal a • ρ.toFiniteMeasure : FiniteMeasure ℝ) :
      Measure ℝ) : Measure ℝ) t =
      Complex.exp ((a : ℂ) * (charFun (ρ : Measure ℝ) t - 1)) := by
  have hcentered :
      ∫ x, (Complex.exp (t * x * Complex.I) - 1) ∂(ρ : Measure ℝ) =
        charFun (ρ : Measure ℝ) t - 1 := by
    -- The nonconstant part is the characteristic function, and the constant part
    -- contributes the total mass `1`.
    rw [integral_sub (integrable_complexExpKernel (μ := (ρ : Measure ℝ)) t)
      (integrable_const (1 : ℂ)), MeasureTheory.charFun_apply_real]
    simp
  rw [charFun_compoundPoissonMeasure]
  congr 1
  have hscaledMeasure :
      ((Real.toNNReal a • ρ.toFiniteMeasure : FiniteMeasure ℝ) : Measure ℝ) =
        (Real.toNNReal a : ENNReal) • (ρ : Measure ℝ) := by
    rw [FiniteMeasure.toMeasure_smul, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
    rfl
  rw [hscaledMeasure, integral_smul_measure, hcentered]
  change ((Real.toNNReal a : ENNReal).toReal : ℂ) * (charFun (ρ : Measure ℝ) t - 1) =
    (a : ℂ) * (charFun (ρ : Measure ℝ) t - 1)
  simp [Real.toNNReal_of_nonneg ha]

/-- For a probability jump law `ρ` and a natural rate `n`, the compound Poisson
law with intensity `n` times `ρ` has characteristic function
`exp (n * (charFun ρ t - 1))`. -/
theorem charFun_compoundPoissonMeasure_nat_smul_probability
    (ρ : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    charFun (compoundPoissonMeasure (((n : NNReal) • ρ.toFiniteMeasure : FiniteMeasure ℝ) :
      Measure ℝ) : Measure ℝ) t =
      Complex.exp ((n : ℂ) * (charFun (ρ : Measure ℝ) t - 1)) := by
  simpa using charFun_compoundPoissonMeasure_real_smul_probability
    ρ (a := (n : ℝ)) (Nat.cast_nonneg n) t

-- Proof sketch: compare the characteristic functions of both sides using
-- `charFun_compoundPoissonMeasure`, reduce the exponent for `μ + ν` to the sum of the separate
-- exponents, use uniqueness of characteristic functions for finite measures on `ℝ`, and then
-- pass back to bundled probability measures via extensionality of the underlying measures.
/-- Compound Poisson measures form an additive convolution semigroup in the intensity measure. -/
theorem compoundPoissonMeasure_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    compoundPoissonMeasure (μ + ν) = compoundPoissonMeasure μ * compoundPoissonMeasure ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext t
  have hμint : Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I) - 1) (μ := μ) :=
    (integrable_complexExpKernel (μ := μ) t).sub (integrable_const (1 : ℂ))
  have hνint : Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I) - 1) (μ := ν) :=
    (integrable_complexExpKernel (μ := ν) t).sub (integrable_const (1 : ℂ))
  -- Proof comment: the Lévy exponents add under `μ + ν`, and convolution multiplies
  -- characteristic functions.
  rw [MeasureTheory.ProbabilityMeasure.toMeasure_mul, MeasureTheory.charFun_conv,
    charFun_compoundPoissonMeasure, charFun_compoundPoissonMeasure,
    charFun_compoundPoissonMeasure]
  rw [integral_add_measure hμint hνint, Complex.exp_add]

/-- The `(n + 1)`st convolution power of `CPoi_{c • ν}` has intensity
`((n + 1 : ℝ≥0) * c) • ν`. -/
private theorem compoundPoissonMeasure_pow_succ
    (ν : Measure ℝ) [IsFiniteMeasure ν] (c : NNReal) :
    ∀ n : ℕ,
      (compoundPoissonMeasure (c • ν)) ^ (n + 1) =
        compoundPoissonMeasure ((((n + 1 : ℕ) : NNReal) * c) • ν) := by
  intro n
  induction n with
  | zero =>
      -- Proof comment: the first convolution power is the measure itself, with intensity `1 * c`.
      simp
  | succ n ih =>
      -- Proof comment: apply the additive semigroup law once more and normalize the resulting
      -- intensity measure on each measurable set.
      rw [pow_succ, ih, ← compoundPoissonMeasure_add]
      congr 1
      ext s hs
      simp [Measure.add_apply, Measure.smul_apply]
      ring_nf

-- Proof sketch: for each `n`, apply `compoundPoissonMeasure_add` repeatedly to split the
-- intensity measure into `n + 1` equal parts, yielding an `(n + 1)`-fold convolution root.
/-- Every compound Poisson measure is infinitely divisible. -/
instance compoundPoissonMeasure_infinitelyDivisible (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ProbabilityMeasure.IsInfinitelyDivisible (compoundPoissonMeasure ν) := by
  refine ⟨fun n ↦ ?_⟩
  refine ⟨compoundPoissonMeasure ((((n : ℕ) : NNReal)⁻¹) • ν), ?_⟩
  have hpow := compoundPoissonMeasure_pow_succ ν ((((n : ℕ) : NNReal)⁻¹)) n.natPred
  rw [n.natPred_add_one] at hpow
  have hn0 : (((n : ℕ) : NNReal)) ≠ 0 := by
    exact_mod_cast n.ne_zero
  have hcancel : (((n : ℕ) : NNReal) * (((n : ℕ) : NNReal)⁻¹)) = 1 :=
    mul_inv_cancel₀ hn0
  rw [hcancel] at hpow
  simpa only [one_smul] using hpow

end MeasureTheory
