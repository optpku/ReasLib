/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LSeries.ExplicitFormula
import ReasLib.Analysis.SpecialFunctions.Gaussian.Laplace

/-!
# The explicit formula at positive heat times

Tilting the Euclidean heat kernel by exp(−x/2) makes the two pole terms
equal and identifies the two prime sums. The arithmetic side below
involves only a digamma integral and a Gaussian sum over prime powers.
The spectral expansion is unconditional, also for zeros off the line.
-/

noncomputable section

open Complex MeasureTheory LaplaceTransform Gaussian
open scoped ArithmeticFunction

namespace riemannZeta

/-- The real prime-power summand at heat time t. -/
def heatPrime (t : ℝ) (n : ℕ) : ℝ :=
  2 * Λ n / Real.sqrt n * heatKernel t (Real.log n)

/-- The density from the archimedean factor, damped by heat flow. -/
def heatGamma (t u : ℝ) : ℝ :=
  (digamma ((1/2 + (u : ℂ) * I)/2)).re * Real.exp (-u ^ 2 * t)

/-- The arithmetic side of the heat trace identity, defined without zeros. -/
def heatExpression (t : ℝ) : ℝ :=
  2 * Real.exp (t / 4) + 1 / (2 * Real.pi) * (∫ u, heatGamma t u) -
    Real.log Real.pi * heatKernel t (0 : ℝ) - ∑' n, heatPrime t n

variable {t : ℝ}

private abbrev heatTest (t : ℝ) := tiltedHeatKernel t (-1/2)

private theorem bilateral_heatTest (ht : 0 < t) (s : ℂ) :
    bilateral (heatTest t) (-s) = cexp (t * (s - 1/2) ^ 2) := by
  rw [heatTest, bilateral_tiltedHeatKernel ht]
  ring_nf

private theorem primeWeight_heatTest (ht : 0 < t) (n : ℕ) :
    primeWeight (heatTest t) n = (heatPrime t n : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [primeWeight, heatPrime]
  have hpos : 0 < (n : ℝ) := by positivity
  have he : cexp ((Real.log n : ℂ) / 2) = (Real.sqrt n : ℂ) := by
    rw [← ofReal_ofNat (n := 2), ← ofReal_div, ← ofReal_exp, Real.exp_half, Real.exp_log hpos]
  have heven : heatKernel t (-Real.log n) = heatKernel t (Real.log n) := by
    rw [heatKernel_real ht, heatKernel_real ht, neg_sq]
  have hsq : (Real.sqrt n : ℂ) ^ 2 = n := by exact_mod_cast Real.sq_sqrt hpos.le
  have hs : (Real.sqrt n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [primeWeight, heatPrime, heatTest, tiltedHeatKernel, tiltedHeatKernel, heven, ofReal_neg,
    show (-1/2:ℂ) * (Real.log n : ℂ) = -((Real.log n : ℂ) / 2) by ring,
    show (-1/2:ℂ) * -(Real.log n : ℂ) = (Real.log n : ℂ) / 2 by ring,
    Complex.exp_neg, he]
  push_cast
  field_simp
  ring_nf
  rw [hsq]
  ring

private theorem criticalGammaIntegrand_heatTest (ht : 0 < t) (u : ℝ) :
    criticalGammaIntegrand (heatTest t) u = (heatGamma t u : ℂ) := by
  rw [criticalGammaIntegrand, heatGamma, bilateral_heatTest ht, ofReal_mul, ofReal_exp]
  push_cast
  rw [add_sub_cancel_left, mul_pow, I_sq]
  ring_nf

private theorem heatTest_explicit (ht : 0 < t) : ExplicitTest (heatTest t) 1 2 :=
  smoothStrip_tiltedHeatKernel ht _ _ _ _

theorem summable_heatPrime (ht : 0 < t) : Summable (heatPrime t) := by
  apply Complex.summable_ofReal.mp
  simpa only [funext (primeWeight_heatTest ht)] using (explicitFormula (heatTest_explicit ht) one_pos).2.1

theorem integrable_heatGamma (ht : 0 < t) : Integrable (heatGamma t) := by
  have h := (integrable_criticalGammaIntegrand (heatTest_explicit ht) one_pos).re
  change Integrable (fun x ↦ (criticalGammaIntegrand (heatTest t) x).re) at h
  simpa only [criticalGammaIntegrand_heatTest ht, ofReal_re] using h

/-- Spectral expansion with multiplicities. No restriction on the real
parts of the zeros beyond what is known unconditionally is needed. -/
theorem hasSum_heatExpression (ht : 0 < t) :
    HasSum (fun ρ : NontrivialZero ↦
      (order ρ : ℂ) * cexp (t * ((ρ : ℂ) - 1/2) ^ 2)) (heatExpression t : ℂ) := by
  obtain ⟨hs, _, he⟩ := explicitFormula (heatTest_explicit ht) one_pos
  have hz : bilateral (heatTest t) 0 = cexp (t / 4) := by
    simpa only [neg_zero, show (t : ℂ) * (0 - 1/2 : ℂ) ^ 2 = t / 4 by ring] using
      bilateral_heatTest ht 0
  have h₀ : heatTest t 0 = heatKernel t (0 : ℝ) := by simp [heatTest, tiltedHeatKernel]
  have hγ : gammaTerm (heatTest t) =
      ((1 / (2 * Real.pi) * ∫ u, heatGamma t u : ℝ) : ℂ) := by
    rw [gammaTerm, ofReal_mul]
    simp only [criticalGammaIntegrand_heatTest ht]
    refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
    exact integral_ofReal (𝕜 := ℂ) (μ := volume) (f := heatGamma t)
  rw [bilateral_heatTest ht, hz, h₀, hγ,
    show (t : ℂ) * (1 - 1/2 : ℂ) ^ 2 = t / 4 by ring] at he
  simp only [primeWeight_heatTest ht] at he
  rw [heatExpression, ofReal_sub, ofReal_sub, ofReal_add, ofReal_mul, ofReal_exp, ofReal_div,
    ofReal_ofNat, ofReal_ofNat, ofReal_mul (Real.log Real.pi), Complex.ofReal_tsum, two_mul, ← he]
  refine hs.hasSum.congr_fun fun ρ ↦ ?_
  rw [zeroWeight, bilateral_heatTest ht]

end riemannZeta
