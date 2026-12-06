/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.SpecialFunctions.KernelMomentEvaluation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Beta

/-!
# Beta and gamma evaluations of kernel moments

The kernel moments on the positive half-line have beta-integral, gamma-ratio,
and factorial-denominator formulas.
-/

open MeasureTheory

/- vogel | Chap07.Prop_7_20 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_20
Proposition 7.20 (1). If `0 < s + 1` and `0 < (j : ℝ) * p - s - 1`, the kernel
moment is `1 / p` times the real part of the complex beta integral at the
normalized decay and near-zero parameters, in that order.
-/
#check (_root_.KernelMoment.integral_eq_betaIntegral :
  ∀ {p s : ℝ} {j : ℕ}, 0 < s + 1 → 0 < (j : ℝ) * p - s - 1 →
    KernelMoment.integral p j s =
      (1 / p) *
        (Complex.betaIntegral
          ((((j : ℝ) * p - s - 1) / p : ℝ) : ℂ)
          (((s + 1) / p : ℝ) : ℂ)).re)

/- Under the same positivity hypotheses, the beta evaluation gives the real
gamma ratio with denominator `p * Real.Gamma (j : ℝ)`. -/
#check (_root_.KernelMoment.integral_eq_gamma_mul_gamma_div_gamma :
  ∀ {p s : ℝ} {j : ℕ}, 0 < s + 1 → 0 < (j : ℝ) * p - s - 1 →
    KernelMoment.integral p j s =
      (Real.Gamma (((j : ℝ) * p - s - 1) / p) * Real.Gamma ((s + 1) / p)) /
        (p * Real.Gamma (j : ℝ)))

/- Proposition 7.20 (2). The identity `Real.Gamma (j : ℝ) = (Nat.factorial (j - 1) : ℝ)`
for positive natural `j` gives the factorial denominator. -/
#check (_root_.KernelMoment.integral_eq_gamma_mul_gamma_div_factorial :
  ∀ {p s : ℝ} {j : ℕ}, 0 < s + 1 → 0 < (j : ℝ) * p - s - 1 →
    KernelMoment.integral p j s =
      (Real.Gamma (((j : ℝ) * p - s - 1) / p) * Real.Gamma ((s + 1) / p)) /
        (p * (Nat.factorial (j - 1) : ℝ)))

/- The beta-prime integral on the positive half-line is the real part of the
complex beta integral for positive real shape parameters. -/
#check (_root_.Real.integral_betaPrime_eq_betaIntegral_re :
  ∀ {a b : ℝ}, 0 < a → 0 < b →
    (∫ y in Set.Ioi (0 : ℝ), y ^ (b - 1) / (1 + y) ^ (a + b)) =
      (Complex.betaIntegral (a : ℂ) (b : ℂ)).re)
