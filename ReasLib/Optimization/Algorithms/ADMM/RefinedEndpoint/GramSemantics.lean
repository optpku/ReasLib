/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Analysis.InnerProductSpace.FourierFamily
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.FourierRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier formulas for the period-1024 Gram matrix

The real inner product of two normalized Fourier vectors depends on their cyclic
phase displacement. Squaring the normalization leaves the mode multiplicity
divided by the period, with multiplicity one at the Nyquist mode and two elsewhere.
After accounting for the common coefficient denominator, the eta and scaled
multiplier diagonal blocks are cosine sums with rational coefficients. Their cross
block also includes a sine sum, with its sign fixed by complex conjugation.
-/

@[expose] public section

namespace ConsensusADMM.RefinedEndpoint.Certificate

open Period1024
open scoped BigOperators RealInnerProductSpace

/-- The actual normalized Fourier Gram formula. All irrational normalization
factors cancel before any numerical enclosure is used. -/
theorem normalized_fourier_inner (a b : Coordinate → ℂ) (i j : Phase) :
    inner ℝ (fourierFamily phase (fun h ↦ (normalization h : ℂ) * a h) i)
      (fourierFamily phase (fun h ↦ (normalization h : ℂ) * b h) j) =
      ∑ h, (Period1024.multiplicity h / ADMM.RefinedEndpoint.Data.period) *
        (phase h (j - i) * (b h * star (a h))).re := by
  simpa only [normalization_sq] using
    fourierFamily_inner_weighted phase normalization a b phase_mul_star i j

/-- The first diagonal Gram block uses the squared norm of the first coefficient and the phase at displacement j − i. -/
theorem eta_inner (i j : Phase) :
    inner ℝ (eta i) (eta j) =
      ∑ h, (Period1024.multiplicity h / ADMM.RefinedEndpoint.Data.period) *
        (phase h (j - i) * (etaCoefficient h * star (etaCoefficient h))).re := by
  exact normalized_fourier_inner etaCoefficient etaCoefficient i j

/-- The multiplier diagonal Gram block uses the squared norm of the multiplier coefficient and the phase at displacement j − i. -/
theorem scaledMultiplier_inner (i j : Phase) :
    inner ℝ (scaledMultiplier i) (scaledMultiplier j) =
      ∑ h, (Period1024.multiplicity h / ADMM.RefinedEndpoint.Data.period) *
        (phase h (j - i) *
          (multiplierCoefficient h * star (multiplierCoefficient h))).re := by
  exact normalized_fourier_inner multiplierCoefficient multiplierCoefficient i j

/-- The cross Gram block pairs the multiplier coefficient with the conjugate of the first coefficient at displacement j − i. -/
theorem eta_scaledMultiplier_inner (i j : Phase) :
    inner ℝ (eta i) (scaledMultiplier j) =
      ∑ h, (Period1024.multiplicity h / ADMM.RefinedEndpoint.Data.period) *
        (phase h (j - i) *
          (multiplierCoefficient h * star (etaCoefficient h))).re := by
  exact normalized_fourier_inner etaCoefficient multiplierCoefficient i j

/-- The rational Fourier multiplicity is one at the Nyquist mode and two at every other mode. -/
noncomputable def rationalModeMultiplicity (h : Coordinate) : ℚ :=
  if mode h = ADMM.RefinedEndpoint.Data.period / 2 then 1 else 2

/-- Common rational normalization after the square roots have cancelled. -/
noncomputable def modeWeight (h : Coordinate) : ℚ :=
  rationalModeMultiplicity h / ADMM.RefinedEndpoint.Data.period /
    (ADMM.RefinedEndpoint.Data.denominator : ℚ) ^ 2

/-- The first diagonal cosine coefficient is the common weight times the squared norm of the first numerator pair. -/
noncomputable def firstGramCoefficient (h : Coordinate) : ℚ :=
  modeWeight h * (((factor h).etaRe : ℚ) ^ 2 + ((factor h).etaIm : ℚ) ^ 2)

/-- The multiplier diagonal cosine coefficient is the common weight times the squared norm of the multiplier numerator pair. -/
noncomputable def secondGramCoefficient (h : Coordinate) : ℚ :=
  modeWeight h * (((factor h).wRe : ℚ) ^ 2 + ((factor h).wIm : ℚ) ^ 2)

/-- The cross cosine coefficient is the common weight times the dot product of the two numerator pairs. -/
noncomputable def crossRealCoefficient (h : Coordinate) : ℚ :=
  modeWeight h * ((factor h).etaRe * (factor h).wRe + (factor h).etaIm * (factor h).wIm)

/-- The cross sine coefficient weights the first imaginary numerator times the multiplier real numerator
minus the first real numerator times the multiplier imaginary numerator. -/
noncomputable def crossSineCoefficient (h : Coordinate) : ℚ :=
  modeWeight h * ((factor h).etaIm * (factor h).wRe - (factor h).etaRe * (factor h).wIm)

/-- The rational mode weight casts to the real multiplicity divided by the period and the squared common denominator. -/
theorem modeWeight_cast (h : Coordinate) :
    (modeWeight h : ℝ) = Period1024.multiplicity h / ADMM.RefinedEndpoint.Data.period /
      (ADMM.RefinedEndpoint.Data.denominator : ℝ) ^ 2 := by
  by_cases hm : mode h = ADMM.RefinedEndpoint.Data.period / 2 <;>
    simp [modeWeight, rationalModeMultiplicity, Period1024.multiplicity, hm]

/-- The first diagonal Gram block is a rational cosine sum. -/
theorem eta_inner_rational (i j : Phase) :
    inner ℝ (eta i) (eta j) =
      ∑ h, (firstGramCoefficient h : ℝ) * (phase h (j - i)).re := by
  rw [eta_inner]
  apply Finset.sum_congr rfl
  intro h _
  rw [Complex.gram_product_re]
  simp only [etaCoefficient_re, etaCoefficient_im]
  simp only [firstGramCoefficient, Rat.cast_mul, Rat.cast_add, Rat.cast_pow,
    Rat.cast_intCast, modeWeight_cast]
  have hd : (ADMM.RefinedEndpoint.Data.denominator : ℝ) ≠ 0 := by
    norm_num [ADMM.RefinedEndpoint.Data.denominator]
  field_simp [hd]
  ring

/-- The multiplier diagonal Gram block is a rational cosine sum. -/
theorem scaledMultiplier_inner_rational (i j : Phase) :
    inner ℝ (scaledMultiplier i) (scaledMultiplier j) =
      ∑ h, (secondGramCoefficient h : ℝ) * (phase h (j - i)).re := by
  rw [scaledMultiplier_inner]
  apply Finset.sum_congr rfl
  intro h _
  rw [Complex.gram_product_re]
  simp only [multiplierCoefficient_re, multiplierCoefficient_im]
  simp only [secondGramCoefficient, Rat.cast_mul, Rat.cast_add, Rat.cast_pow,
    Rat.cast_intCast, modeWeight_cast]
  have hd : (ADMM.RefinedEndpoint.Data.denominator : ℝ) ≠ 0 := by
    norm_num [ADMM.RefinedEndpoint.Data.denominator]
  field_simp [hd]
  ring

/-- The cross Gram block is exactly the rational cosine-plus-sine formula. -/
theorem eta_scaledMultiplier_inner_rational (i j : Phase) :
    inner ℝ (eta i) (scaledMultiplier j) =
      ∑ h, ((crossRealCoefficient h : ℝ) * (phase h (j - i)).re +
        (crossSineCoefficient h : ℝ) * (phase h (j - i)).im) := by
  rw [eta_scaledMultiplier_inner]
  apply Finset.sum_congr rfl
  intro h _
  rw [Complex.gram_product_re]
  simp only [etaCoefficient_re, etaCoefficient_im,
    multiplierCoefficient_re, multiplierCoefficient_im]
  simp only [crossRealCoefficient, crossSineCoefficient, Rat.cast_mul, Rat.cast_add,
    Rat.cast_sub, Rat.cast_intCast, modeWeight_cast]
  have hd : (ADMM.RefinedEndpoint.Data.denominator : ℝ) ≠ 0 := by
    norm_num [ADMM.RefinedEndpoint.Data.denominator]
  field_simp [hd]

end ConsensusADMM.RefinedEndpoint.Certificate
