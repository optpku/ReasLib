/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import ReasLib.Probability.Distributions.LevyKhinchin
public import ReasLib.Probability.InfiniteDivisibility

import ReasLib.Probability.Distributions.LevyKhinchin.Transform

/-!
# Stable Lévy measures and characteristic exponents

The stable Lévy density is proportional to `|x|^(-α-1)`, with separate
coefficients on the positive and negative half-lines. The normalized exponent
uses zero Gaussian coefficient and, for `α ≠ 1`, drift `(cPlus - cMinus) / (α - 1)`.
At index one an arbitrary drift contributes a separate linear term to the
exponent, hence a phase factor to the characteristic function.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

public section

open MeasureTheory

noncomputable section

namespace ProbabilityTheory

/-- The stable Lévy density with index `α` and one-sided coefficients `c⁻`, `c⁺`. -/
@[expose]
def stableLevyDensity (α cMinus cPlus : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then
    cMinus * (-x) ^ (-α - 1)
  else if 0 < x then
    cPlus * x ^ (-α - 1)
  else
    0

/-- The stable Lévy measure with index `α` and one-sided coefficients `c⁻`, `c⁺`. -/
@[expose]
noncomputable def stableLevyMeasure (α cMinus cPlus : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (stableLevyDensity α cMinus cPlus x))

end ProbabilityTheory

namespace MeasureTheory.ProbabilityMeasure

open ProbabilityTheory (stableLevyMeasure)

/-- The chosen stable Lévy–Khintchin exponent with zero Gaussian coefficient and jump measure
`stableLevyMeasure α cMinus cPlus`. The drift is `(cPlus - cMinus) / (α - 1)` for `α ≠ 1`
and zero for `α = 1`. In the index-one branch a free drift contributes a separate linear phase. -/
@[expose]
def stableLevyExponent (α cMinus cPlus : ℝ) (t : ℝ) : ℂ :=
  if α = 1 then
    levyKhinchinExponent
      { sigma2 := 0
        b := 0
        ν := stableLevyMeasure 1 cMinus cPlus } t
  else
    levyKhinchinExponent
      { sigma2 := 0
        b := (cPlus - cMinus) / (α - 1)
        ν := stableLevyMeasure α cMinus cPlus } t

/-- For an infinitely divisible law with index `0 < α < 2`, nonnegative one-sided coefficients
of positive sum, and representing triple `(0, b, stableLevyMeasure α cMinus cPlus)`, the
Lévy–Khintchin exponent equals the normalized stable exponent plus the linear term `i b t` at
`α = 1`, provided `b = (cPlus - cMinus) / (α - 1)` for `α ≠ 1`. -/
theorem levyKhinchinExponent_eq_stableLevyExponent
    (μ : ProbabilityMeasure ℝ) (α cMinus cPlus b : ℝ)
    (hμ : IsInfinitelyDivisible μ)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (hcMinus : 0 ≤ cMinus) (hcPlus : 0 ≤ cPlus)
    (hcoeff : 0 < cMinus + cPlus)
    (htriple :
      HasLevyKhinchinRepresentation μ
        { sigma2 := 0, b := b, ν := stableLevyMeasure α cMinus cPlus })
    (hb :
      α ≠ 1 →
        b = (cPlus - cMinus) / (α - 1))
    (t : ℝ) :
    levyKhinchinExponent
      { sigma2 := 0, b := b, ν := stableLevyMeasure α cMinus cPlus } t =
      stableLevyExponent α cMinus cPlus t +
        if α = 1 then Complex.ofReal (b * t) * Complex.I else 0 := by
  let _ := μ
  let _ := hμ
  let _ := hα₀
  let _ := hα₂
  let _ := hcMinus
  let _ := hcPlus
  let _ := hcoeff
  let _ := htriple
  by_cases hα : α = 1
  · subst hα
    simpa [stableLevyExponent] using
      (levyKhinchinExponent_addDrift
        { sigma2 := 0, b := 0, ν := stableLevyMeasure 1 cMinus cPlus } b t)
  · rw [hb hα]
    simp [stableLevyExponent, hα]

/-- For an infinitely divisible law with index `0 < α < 2`, nonnegative one-sided coefficients
of positive sum, and representing triple `(0, b, stableLevyMeasure α cMinus cPlus)`, the
characteristic function is the exponential of the normalized stable exponent plus the linear term
`i b t` at `α = 1`, provided `b = (cPlus - cMinus) / (α - 1)` for `α ≠ 1`. -/
theorem charFun_eq_exp_stableLevyExponent
    (μ : ProbabilityMeasure ℝ) (α cMinus cPlus b : ℝ)
    (hμ : IsInfinitelyDivisible μ)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (hcMinus : 0 ≤ cMinus) (hcPlus : 0 ≤ cPlus)
    (hcoeff : 0 < cMinus + cPlus)
    (htriple :
      HasLevyKhinchinRepresentation μ
        { sigma2 := 0, b := b, ν := stableLevyMeasure α cMinus cPlus })
    (hb :
      α ≠ 1 →
        b = (cPlus - cMinus) / (α - 1))
    (t : ℝ) :
    charFun (μ : Measure ℝ) t =
      Complex.exp
        (stableLevyExponent α cMinus cPlus t +
          if α = 1 then Complex.ofReal (b * t) * Complex.I else 0) := by
  calc
    charFun (μ : Measure ℝ) t =
      Complex.exp
        (levyKhinchinExponent
          { sigma2 := 0, b := b, ν := stableLevyMeasure α cMinus cPlus } t) := by
            exact htriple.charFun_eq_exp t
    _ = Complex.exp
          (stableLevyExponent α cMinus cPlus t +
            if α = 1 then Complex.ofReal (b * t) * Complex.I else 0) := by
              rw [levyKhinchinExponent_eq_stableLevyExponent μ α cMinus cPlus b hμ hα₀ hα₂
                hcMinus hcPlus hcoeff htriple hb t]

end MeasureTheory.ProbabilityMeasure
