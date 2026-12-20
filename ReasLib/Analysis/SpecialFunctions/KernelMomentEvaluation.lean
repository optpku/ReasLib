/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Beta
public import ReasLib.Analysis.SpecialFunctions.KernelMoment
public import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Beta and gamma evaluations of kernel moments

The moment with integrand `x^s / (1 + x^p)^j` over the positive real
axis converges under `0 < s + 1 < j * p`. Substituting `y = x^p`
expresses it as `1 / p` times a beta integral with parameters
`(j * p - s - 1) / p` and `(s + 1) / p`.

The beta–gamma identity gives a quotient of gamma values and shows
the moment is positive. For a natural denominator exponent `j`,
the denominator includes the factor `(j - 1)!`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

open MeasureTheory

namespace KernelMoment

variable {p s : ℝ} {j : ℕ}

/-- The kernel moment's convergence inequalities imply positivity of the exponent
and index, and give positive normalized beta parameters whose sum is the index. -/
private lemma kernelMomentParametersPos
    (hs : 0 < s + 1) (hDecay : 0 < (j : ℝ) * p - s - 1) :
    0 < (j : ℝ) ∧
      0 < p ∧
      0 < (((j : ℝ) * p - s - 1) / p) ∧
      0 < ((s + 1) / p) ∧
      (((j : ℝ) * p - s - 1) / p) + ((s + 1) / p) = (j : ℝ) := by
  -- First exclude the degenerate case `j = 0`, which would contradict the two source inequalities.
  have hj_nat_ne : j ≠ 0 := by
    intro hj
    subst hj
    norm_num at hDecay
    linarith
  have hj_pos : 0 < (j : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hj_nat_ne
  -- The two source inequalities imply `(j : ℝ) * p > 0`, hence `p > 0`.
  have hjp_pos : 0 < (j : ℝ) * p := by
    linarith
  have hp : 0 < p := by
    have : 0 < ((j : ℝ) * p) / (j : ℝ) := div_pos hjp_pos hj_pos
    simpa [hj_pos.ne'] using this
  have ha : 0 < (((j : ℝ) * p - s - 1) / p) := div_pos hDecay hp
  have hb : 0 < ((s + 1) / p) := div_pos hs hp
  -- The two normalized parameters telescope back to `j`.
  have hsum : (((j : ℝ) * p - s - 1) / p) + ((s + 1) / p) = (j : ℝ) := by
    calc
      (((j : ℝ) * p - s - 1) / p) + ((s + 1) / p)
          = (((j : ℝ) * p - s - 1) + (s + 1)) / p := by
              rw [← add_div]
      _ = ((j : ℝ) * p) / p := by ring
      _ = (j : ℝ) := by rw [mul_div_cancel_right₀ _ hp.ne']
  exact ⟨hj_pos, hp, ha, hb, hsum⟩

/-- For positive `p` and `u`, the Jacobian of `u ↦ u ^ p` converts the
transformed power-law integrand back to the kernel integrand. -/
private lemma kernelMomentRpowSubstitutionIntegrand
    (hp : 0 < p) {u : ℝ} (hu : 0 < u) :
    p * u ^ (p - 1) *
        ((1 / p) * ((u ^ p) ^ (((s + 1) / p) - 1) / (1 + u ^ p) ^ j)) =
      u ^ s / (1 + u ^ p) ^ j := by
  have hpow : (u ^ p) ^ (((s + 1) / p) - 1) = u ^ (s + 1 - p) := by
    calc
      (u ^ p) ^ (((s + 1) / p) - 1) = u ^ (p * (((s + 1) / p) - 1)) := by
        rw [← Real.rpow_mul hu.le]
      _ = u ^ (s + 1 - p) := by
        congr 1
        field_simp [hp.ne']
  have hcancel : p * (1 / p) = 1 := by
    field_simp [hp.ne']
  have hexp : u ^ (p - 1) * u ^ (s + 1 - p) = u ^ s := by
    rw [← Real.rpow_add hu]
    ring_nf
  -- After canceling the Jacobian factor, the exponents add up to the original power `s`.
  calc
    p * u ^ (p - 1) *
        ((1 / p) * ((u ^ p) ^ (((s + 1) / p) - 1) / (1 + u ^ p) ^ j))
        = p * u ^ (p - 1) * ((1 / p) * (u ^ (s + 1 - p) / (1 + u ^ p) ^ j)) := by
            rw [hpow]
    _ = (p * (1 / p)) * (u ^ (p - 1) * (u ^ (s + 1 - p) / (1 + u ^ p) ^ j)) := by ring
    _ = u ^ (p - 1) * (u ^ (s + 1 - p) / (1 + u ^ p) ^ j) := by rw [hcancel, one_mul]
    _ = (u ^ (p - 1) * u ^ (s + 1 - p)) / (1 + u ^ p) ^ j := by rw [mul_div_assoc]
    _ = u ^ s / (1 + u ^ p) ^ j := by rw [hexp]

/-- For positive real arguments, the real part of the Euler beta integral is
the product of the two Gamma values divided by the Gamma value at their sum. -/
private lemma betaIntegralRe_eq_realGammaRatio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((Complex.betaIntegral (a : ℂ) (b : ℂ)).re) =
      (Real.Gamma a * Real.Gamma b) / Real.Gamma (a + b) := by
  -- Use the real-valued beta API, which already packages the complex-to-real rewrite.
  simpa [ProbabilityTheory.beta] using
    (ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb).symm

/-- For a positive natural index `j`, the Gamma function at `j` equals `(j - 1)!`. -/
private lemma realGammaNatCast_eq_factorialPred (hj : 0 < (j : ℝ)) :
    Real.Gamma (j : ℝ) = (Nat.factorial (j - 1) : ℝ) := by
  have hj_nat : 0 < j := by
    exact_mod_cast hj
  -- Rewrite `j` as `(j - 1) + 1` before applying the standard gamma identity.
  have hcast : (((Nat.pred j) + 1 : ℕ) : ℝ) = (j : ℝ) := by
    exact_mod_cast (Nat.succ_pred_eq_of_pos hj_nat)
  calc
    Real.Gamma (j : ℝ) = Real.Gamma (((Nat.pred j) + 1 : ℕ) : ℝ) := by rw [← hcast]
    _ = (Nat.factorial (Nat.pred j) : ℝ) := by
      simpa using Real.Gamma_nat_eq_factorial (Nat.pred j)
    _ = (Nat.factorial (j - 1) : ℝ) := by
      rw [Nat.pred_eq_sub_one]

/-- If `0 < s + 1` and `0 < (j : ℝ) * p - s - 1`, the kernel moment is
`1 / p` times the real part of the Euler beta integral at the two normalized
parameters `((j * p - s - 1) / p)` and `((s + 1) / p)`, with `j` cast to `ℝ`. -/
theorem integral_eq_betaIntegral
    (hs : 0 < s + 1) (hDecay : 0 < (j : ℝ) * p - s - 1) :
    KernelMoment.integral p j s =
      (1 / p) *
        (Complex.betaIntegral
          ((((j : ℝ) * p - s - 1) / p : ℝ) : ℂ)
          (((s + 1) / p : ℝ) : ℂ)).re := by
  set a : ℝ := (((j : ℝ) * p - s - 1) / p)
  set b : ℝ := ((s + 1) / p)
  rcases kernelMomentParametersPos (p := p) (s := s) (j := j) hs hDecay with
    ⟨hj_pos, hp, ha_raw, hb_raw, hsum_raw⟩
  have ha : 0 < a := by simpa [a] using ha_raw
  have hb : 0 < b := by simpa [b] using hb_raw
  have hsum : a + b = (j : ℝ) := by simpa [a, b] using hsum_raw
  -- First normalize the improper integral with `y = u ^ p`.
  calc
    KernelMoment.integral p j s
        = (1 / p) * ∫ y in Set.Ioi (0 : ℝ), y ^ (b - 1) / (1 + y) ^ j := by
            rw [KernelMoment.integral_def]
            have hrewrite :
                (∫ x in Set.Ioi (0 : ℝ), KernelMoment.integrand p j s x) =
                  ∫ x in Set.Ioi (0 : ℝ),
                    p * x ^ (p - 1) * ((1 / p) * ((x ^ p) ^ (b - 1) / (1 + x ^ p) ^ j)) := by
                  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
                  intro x hx
                  rw [KernelMoment.integrand_def]
                  simpa [b, mul_assoc] using
                    (kernelMomentRpowSubstitutionIntegrand (p := p) (s := s) (j := j) hp hx).symm
            rw [hrewrite]
            have hcomp :
                ∫ x in Set.Ioi (0 : ℝ),
                    p * x ^ (p - 1) * ((1 / p) * ((x ^ p) ^ (b - 1) / (1 + x ^ p) ^ j)) =
                  ∫ y in Set.Ioi (0 : ℝ), (1 / p) * (y ^ (b - 1) / (1 + y) ^ j) := by
                    simpa [smul_eq_mul, mul_assoc] using
                      (MeasureTheory.integral_comp_rpow_Ioi_of_pos (p := p)
                        (g := fun y ↦ (1 / p) * (y ^ (b - 1) / (1 + y) ^ j)) hp)
            rw [hcomp, MeasureTheory.integral_const_mul]
    -- Then rewrite the normalized beta-prime integral using the beta substitution.
    _ = (1 / p) * ∫ y in Set.Ioi (0 : ℝ), y ^ (b - 1) / (1 + y) ^ (a + b) := by
          congr 1
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
          intro y hy
          change y ^ (b - 1) / ((1 + y) ^ j : ℝ) = y ^ (b - 1) / (1 + y) ^ (a + b)
          have hpow : ((1 + y) ^ j : ℝ) = (1 + y) ^ (a + b) := by
            rw [← Real.rpow_natCast (1 + y) j, ← hsum]
          rw [hpow]
    _ = (1 / p) * (Complex.betaIntegral (a : ℂ) (b : ℂ)).re := by
          rw [Real.integral_betaPrime_eq_betaIntegral_re ha hb]
    _ = (1 / p) *
          (Complex.betaIntegral
            ((((j : ℝ) * p - s - 1) / p : ℝ) : ℂ)
            (((s + 1) / p : ℝ) : ℂ)).re := by
          simp [a, b]

/-- Under the kernel moment's convergence inequalities, the moment equals the
product of the Gamma values at the normalized beta parameters divided by
`p * Real.Gamma (j : ℝ)`. -/
theorem integral_eq_gamma_mul_gamma_div_gamma
    (hs : 0 < s + 1) (hDecay : 0 < (j : ℝ) * p - s - 1) :
    KernelMoment.integral p j s =
      (Real.Gamma (((j : ℝ) * p - s - 1) / p) * Real.Gamma ((s + 1) / p)) /
        (p * Real.Gamma (j : ℝ)) := by
  set a : ℝ := (((j : ℝ) * p - s - 1) / p)
  set b : ℝ := ((s + 1) / p)
  rcases kernelMomentParametersPos (p := p) (s := s) (j := j) hs hDecay with
    ⟨hj_pos, hp, ha_raw, hb_raw, hsum_raw⟩
  have ha : 0 < a := by simpa [a] using ha_raw
  have hb : 0 < b := by simpa [b] using hb_raw
  have hsum : a + b = (j : ℝ) := by simpa [a, b] using hsum_raw
  have hGamma_ne : Real.Gamma (a + b) ≠ 0 := by
    exact (Real.Gamma_pos_of_pos (hsum ▸ hj_pos)).ne'
  -- Reuse the beta-integral form, then simplify the beta factor with the gamma identity.
  calc
    KernelMoment.integral p j s = (1 / p) * (Complex.betaIntegral (a : ℂ) (b : ℂ)).re := by
      simpa [a, b] using integral_eq_betaIntegral (p := p) (s := s) (j := j) hs hDecay
    _ = (1 / p) * ((Real.Gamma a * Real.Gamma b) / Real.Gamma (a + b)) := by
      rw [betaIntegralRe_eq_realGammaRatio ha hb]
    _ = (Real.Gamma a * Real.Gamma b) / (p * Real.Gamma (a + b)) := by
      field_simp [hp.ne', hGamma_ne]
    _ = (Real.Gamma (((j : ℝ) * p - s - 1) / p) * Real.Gamma ((s + 1) / p)) /
          (p * Real.Gamma (j : ℝ)) := by
      rw [hsum]

/-- Under the kernel moment's convergence inequalities, the product of the Gamma
values at the normalized beta parameters divided by `p * (j - 1)!` gives the
kernel moment for a natural denominator exponent `j`. -/
theorem integral_eq_gamma_mul_gamma_div_factorial
    (hs : 0 < s + 1) (hDecay : 0 < (j : ℝ) * p - s - 1) :
    KernelMoment.integral p j s =
      (Real.Gamma (((j : ℝ) * p - s - 1) / p) * Real.Gamma ((s + 1) / p)) /
        (p * (Nat.factorial (j - 1) : ℝ)) := by
  rcases kernelMomentParametersPos (p := p) (s := s) (j := j) hs hDecay with
    ⟨hj_pos, hp, ha, hb, hsum⟩
  -- Only the denominator changes: replace `Γ(j)` by the factorial formula.
  calc
    KernelMoment.integral p j s
        = (Real.Gamma (((j : ℝ) * p - s - 1) / p) * Real.Gamma ((s + 1) / p)) /
            (p * Real.Gamma (j : ℝ)) := by
              exact integral_eq_gamma_mul_gamma_div_gamma (p := p) (s := s) (j := j) hs hDecay
    _ = (Real.Gamma (((j : ℝ) * p - s - 1) / p) * Real.Gamma ((s + 1) / p)) /
          (p * (Nat.factorial (j - 1) : ℝ)) := by
            rw [realGammaNatCast_eq_factorialPred (j := j) hj_pos]

/-- A kernel moment with natural denominator power j is strictly positive
under the convergence inequalities 0 < s + 1 and 0 < j * p - s - 1. -/
theorem integral_pos
    (hs : 0 < s + 1) (hDecay : 0 < (j : ℝ) * p - s - 1) :
    0 < KernelMoment.integral p j s := by
  obtain ⟨hj, hp, ha, hb, _⟩ := kernelMomentParametersPos hs hDecay
  rw [integral_eq_gamma_mul_gamma_div_gamma hs hDecay]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (mul_pos hp (Real.Gamma_pos_of_pos hj))

/-- For positive p, the cubic kernel moment I_{p,3}^s is strictly positive
when 0 < s + 1 and 0 < 3 * p - s - 1. -/
theorem integral_pos_three
    {p s : ℝ}
    (h_p : 0 < p) (h_s : 0 < s + 1) (h_decay : 0 < 3 * p - s - 1) :
    0 < KernelMoment.integral p 3 s := by
  apply integral_pos (j := 3) h_s
  simpa only [Nat.cast_ofNat] using h_decay

end KernelMoment
