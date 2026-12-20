/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The beta integral on the positive half-line

For positive shape parameters `a` and `b`, the integral of
`y^(b - 1) / (1 + y)^(a + b)` over `(0, ∞)` equals the real part of the Euler
beta integral at `a` and `b`. The substitution `y ↦ y / (1 + y)` takes
the positive half-line onto the open unit interval.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

open MeasureTheory

namespace Real

/-- The substitution `y ↦ y / (1 + y)` maps the positive real half-line
onto the open unit interval. -/
private lemma betaPrimeSubstitutionImage :
    (fun y : ℝ ↦ y / (1 + y)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy0 : 0 < y := hy
    have hy1 : 0 < 1 + y := by nlinarith
    constructor
    · exact div_pos hy0 hy1
    · exact (div_lt_one hy1).2 (by nlinarith)
  · intro hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    refine ⟨x / (1 - x), div_pos hx.1 hx1, ?_⟩
    have hx1_ne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_comm.mp hx.2.ne)
    field_simp [hx1_ne]
    ring

/-- On the positive real half-line, the Jacobian of `y ↦ y / (1 + y)`
transforms the beta integrand on the unit interval into the beta-prime integrand. -/
private lemma betaPrimeSubstitutionIntegrand {a b y : ℝ} (hy : 0 < y) :
    (1 / (1 + y) ^ (2 : ℕ)) *
        ((y / (1 + y)) ^ (b - 1) * (1 - y / (1 + y)) ^ (a - 1)) =
      y ^ (b - 1) / (1 + y) ^ (a + b) := by
  have hy1 : 0 < 1 + y := by linarith
  have hone : 1 - y / (1 + y) = 1 / (1 + y) := by
    field_simp [hy1.ne']
    ring
  have hpow2 : 1 / (1 + y) ^ (2 : ℕ) = (1 + y) ^ (-2 : ℝ) := by
    rw [one_div, ← Real.rpow_natCast]
    simpa using (Real.rpow_neg hy1.le (2 : ℝ)).symm
  have hpowb : 1 / (1 + y) ^ (b - 1) = (1 + y) ^ (-(b - 1)) := by
    rw [one_div]
    simpa using (Real.rpow_neg hy1.le (b - 1)).symm
  have hpowa : 1 / (1 + y) ^ (a - 1) = (1 + y) ^ (-(a - 1)) := by
    rw [one_div]
    simpa using (Real.rpow_neg hy1.le (a - 1)).symm
  have hpowb' : ((1 + y) ^ (b - 1))⁻¹ = (1 + y) ^ (-(b - 1)) := by
    simpa [one_div] using hpowb
  have hpowa' : ((1 + y) ^ (a - 1))⁻¹ = (1 + y) ^ (-(a - 1)) := by
    simpa [one_div] using hpowa
  have honepow : (1 - y / (1 + y)) ^ (a - 1) = 1 / (1 + y) ^ (a - 1) := by
    rw [hone]
    simpa using (Real.div_rpow (show 0 ≤ (1 : ℝ) by positivity) hy1.le (a - 1))
  -- The Jacobian contributes `(1 + y)⁻²`, and the remaining powers collapse to `a + b`.
  calc
    (1 / (1 + y) ^ (2 : ℕ)) *
        ((y / (1 + y)) ^ (b - 1) * (1 - y / (1 + y)) ^ (a - 1))
        = (1 / (1 + y) ^ (2 : ℕ)) *
            ((y ^ (b - 1) / (1 + y) ^ (b - 1)) * (1 / (1 + y) ^ (a - 1))) := by
              rw [Real.div_rpow hy.le hy1.le, honepow]
    _ = (1 + y) ^ (-2 : ℝ) *
          (y ^ (b - 1) * ((1 + y) ^ (-(b - 1)) * (1 + y) ^ (-(a - 1)))) := by
            rw [hpow2, div_eq_mul_inv, hpowb', hpowa]
            ring
    _ = y ^ (b - 1) *
          ((1 + y) ^ (-2 : ℝ) * ((1 + y) ^ (-(b - 1)) * (1 + y) ^ (-(a - 1)))) := by
            ring
    _ = y ^ (b - 1) * (1 + y) ^ (-(a + b)) := by
          rw [← Real.rpow_add hy1, ← Real.rpow_add hy1]
          congr 1
          ring
    _ = y ^ (b - 1) / (1 + y) ^ (a + b) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hy1.le (a + b)]

/-- For positive real shape parameters `a` and `b`, the beta-prime integral on the
positive real half-line equals the real part of the Euler beta integral at `a` and `b`. -/
theorem integral_betaPrime_eq_betaIntegral_re {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ y in Set.Ioi (0 : ℝ), y ^ (b - 1) / (1 + y) ^ (a + b)) =
      ((Complex.betaIntegral (a : ℂ) (b : ℂ)).re) := by
  have hf' :
      ∀ y ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun y : ℝ ↦ y / (1 + y)) (1 / (1 + y) ^ (2 : ℕ)) (Set.Ioi 0) y := by
    intro y hy
    have hy1_pos : 0 < 1 + y := by nlinarith [show 0 < y from hy]
    have hy1 : 1 + y ≠ 0 := hy1_pos.ne'
    -- Differentiate the rational substitution before simplifying its derivative.
    change HasDerivWithinAt (id / fun x : ℝ => 1 + x) (1 / (1 + y) ^ (2 : ℕ)) (Set.Ioi 0) y
    simpa [pow_two, hy1] using
      ((hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) hy1).hasDerivWithinAt
  have hmono : MonotoneOn (fun y : ℝ ↦ y / (1 + y)) (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx1 : 0 < 1 + x := by nlinarith [show 0 < x from hx]
    have hy1 : 0 < 1 + y := by nlinarith [show 0 < y from hy]
    refine (div_le_div_iff₀ hx1 hy1).2 ?_
    nlinarith
  have hchange :=
    MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi hf' hmono (fun x : ℝ ↦ x ^ (b - 1) * (1 - x) ^ (a - 1))
  -- Push the integral from `(0, ∞)` to `(0, 1)` using the explicit rational substitution.
  have hBetaDomain :
      (∫ y in Set.Ioi (0 : ℝ), y ^ (b - 1) / (1 + y) ^ (a + b)) =
        ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (b - 1) * (1 - x) ^ (a - 1) := by
    calc
      (∫ y in Set.Ioi (0 : ℝ), y ^ (b - 1) / (1 + y) ^ (a + b))
          = ∫ y in Set.Ioi (0 : ℝ),
              (1 / (1 + y) ^ (2 : ℕ)) *
                ((y / (1 + y)) ^ (b - 1) * (1 - y / (1 + y)) ^ (a - 1)) := by
              refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
              intro y hy
              simpa [one_div] using
                (betaPrimeSubstitutionIntegrand (a := a) (b := b) (y := y) hy).symm
      _ = ∫ x in (fun y : ℝ ↦ y / (1 + y)) '' Set.Ioi (0 : ℝ),
            x ^ (b - 1) * (1 - x) ^ (a - 1) := by
            simpa [smul_eq_mul] using hchange.symm
      _ = ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (b - 1) * (1 - x) ^ (a - 1) := by
            rw [betaPrimeSubstitutionImage]
  -- Finally compare the real beta integral to mathlib's canonical complex beta integral.
  calc
    (∫ y in Set.Ioi (0 : ℝ), y ^ (b - 1) / (1 + y) ^ (a + b))
        = ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (b - 1) * (1 - x) ^ (a - 1) := hBetaDomain
    _ = ((Complex.betaIntegral (b : ℂ) (a : ℂ)).re) := by
          rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num),
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← RCLike.re_to_complex, ← integral_re]
          · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
            norm_cast
            rw [← Complex.ofReal_cpow, ← Complex.ofReal_cpow, RCLike.re_to_complex,
              Complex.re_mul_ofReal, Complex.ofReal_re]
            · have hx1 : 0 ≤ 1 - x := by nlinarith [hx.2]
              exact hx1
            · exact hx.1.le
          · convert Complex.betaIntegral_convergent (u := (b : ℂ)) (v := (a : ℂ))
              (by simpa) (by simpa)
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp), MeasureTheory.IntegrableOn]
    _ = ((Complex.betaIntegral (a : ℂ) (b : ℂ)).re) := by
          rw [Complex.betaIntegral_symm]

end Real
