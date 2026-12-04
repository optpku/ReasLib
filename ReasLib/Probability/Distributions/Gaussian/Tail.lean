module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian tail bounds

For the standard Gaussian density `φ` and `x > 0`, the right-tail probability
at `x` lies between `φ(x) / (x + 1/x)` and `φ(x) / x`. These Mills bounds also
apply to any random variable with standard Gaussian law. For a centered
Gaussian with variance `ε > 0`, the Chernoff bound gives
`2 * exp (-r^2 / (2 * ε))` as an upper bound for the probability of lying at
distance at least `r > 0` from zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 22 and 23.
-/

public section

open Filter MeasureTheory

namespace ProbabilityTheory

/-- The standard Gaussian right tail is the integral of its density over
`Set.Ioi x`. -/
private lemma gaussianRealRealIci_eq_tailIntegral (x : ℝ) :
    (gaussianReal 0 1).real (Set.Ici x) = ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun t ↦ gaussianPDFReal_nonneg 0 1 t)]
  simpa using
    (integral_Ici_eq_integral_Ioi (μ := volume) (f := gaussianPDFReal 0 1) (x := x))

/-- The reciprocal map has derivative `-(1 / t ^ 2)` on `(0, ∞)`. -/
private lemma hasDerivAt_one_div (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ 1 / y) (-(1 / t ^ 2)) t := by
  simpa only [one_div] using hasDerivAt_inv ht.ne'

/-- The derivative of `-gaussianPDFReal 0 1` is
`t * gaussianPDFReal 0 1 t`. -/
private lemma hasDerivAt_negStandardGaussianPDF (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -gaussianPDFReal 0 1 y) (t * gaussianPDFReal 0 1 t) t := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  have harg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-t) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hpow.neg.const_mul (1 / 2 : ℝ)
  have hexp :
      HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2) / 2))
        (-(t * Real.exp (-(t ^ 2) / 2))) t := by
    simpa [mul_comm] using harg.exp
  simpa [gaussianPDFReal_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hexp.const_mul (-((Real.sqrt (2 * Real.pi))⁻¹))

/-- The antiderivative `t ↦ -gaussianPDFReal 0 1 t / t` differentiates to
`gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2` on `(0, ∞)`. -/
private lemma hasDerivAt_negStandardGaussianPDFDiv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ -gaussianPDFReal 0 1 y / y)
      (gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2) t := by
  have hmul :
      HasDerivAt
        (fun y : ℝ ↦ (1 / y) * (-gaussianPDFReal 0 1 y))
        ((-(1 / t ^ 2)) * (-gaussianPDFReal 0 1 t) + (1 / t) * (t * gaussianPDFReal 0 1 t)) t :=
    (hasDerivAt_one_div t ht).mul (hasDerivAt_negStandardGaussianPDF t)
  convert hmul using 1
  · funext y
    ring
  · field_simp [ht.ne']
    ring

/-- `-gaussianPDFReal 0 1 t / t` is a constant multiple of
`Real.exp (-(t ^ 2) / 2) * t⁻¹`. -/
private lemma negStandardGaussianPDFDiv_eq_const_mul_exp_mul_inv (t : ℝ) :
    -gaussianPDFReal 0 1 t / t =
      (-((Real.sqrt (2 * Real.pi))⁻¹)) * (Real.exp (-(t ^ 2) / 2) * t⁻¹) := by
  simp [gaussianPDFReal_def, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- The product `Real.exp (-(t ^ 2) / 2) * t⁻¹` tends to `0` at `+∞`. -/
private lemma tendsto_standardGaussianExpMulInvAtTop :
    Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2) * t⁻¹) atTop (nhds 0) := by
  have hquad : Tendsto (fun t : ℝ ↦ -(t ^ 2) / 2) atTop atBot := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (by norm_num : -(1 / 2 : ℝ) < 0)
  have hexp :
      Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) atTop (nhds 0) := by
    exact Real.tendsto_exp_atBot.comp hquad
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  simpa using hexp.mul hinv

/-- `-gaussianPDFReal 0 1 t / t` tends to `0` at `+∞`. -/
private lemma tendsto_negStandardGaussianPDFDivAtTop :
    Tendsto (fun t : ℝ ↦ -gaussianPDFReal 0 1 t / t) atTop (nhds 0) := by
  have hmul :=
    (tendsto_standardGaussianExpMulInvAtTop).const_mul (-((Real.sqrt (2 * Real.pi))⁻¹))
  simpa [negStandardGaussianPDFDiv_eq_const_mul_exp_mul_inv] using hmul

/-- On the closed ray starting at `x > 0`, the derivative of `t ↦ -gaussianPDFReal 0 1 t / t`
is `gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2`. -/
private lemma hasDerivAt_negStandardGaussianPDFDiv_of_memIci
    {x t : ℝ} (hx : 0 < x) (ht : t ∈ Set.Ici x) :
    HasDerivAt
      (fun y : ℝ ↦ -gaussianPDFReal 0 1 y / y)
      (gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2) t := by
  exact hasDerivAt_negStandardGaussianPDFDiv (lt_of_lt_of_le hx ht)

/-- The integrand arising from differentiating
`t ↦ -gaussianPDFReal 0 1 t / t` is nonnegative for every real `t`. -/
private lemma standardGaussianTailDerivativeIntegrandNonneg
    (t : ℝ) :
    0 ≤ gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2 := by
  have hφ : 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1 t
  exact add_nonneg hφ (div_nonneg hφ (sq_nonneg _))

/-- For `x > 0`, the derivative of `t ↦ -gaussianPDFReal 0 1 t / t` is integrable on
`(x, ∞)`. -/
private lemma standardGaussianTailDerivativeIntegrandIntegrable
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ ↦ gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2)
      (Set.Ioi x) := by
  exact
    integrableOn_Ioi_deriv_of_nonneg'
      (fun _ ht ↦ hasDerivAt_negStandardGaussianPDFDiv_of_memIci hx ht)
      (fun t _ ↦ standardGaussianTailDerivativeIntegrandNonneg t)
      tendsto_negStandardGaussianPDFDivAtTop

/-- Integrating the derivative of
`t ↦ -gaussianPDFReal 0 1 t / t` over `(x, ∞)` gives `gaussianPDFReal 0 1 x / x`. -/
private lemma standardGaussianTailDerivativeIntegral_eq
    {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi x, (gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2) =
      gaussianPDFReal 0 1 x / x := by
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun _ ht ↦ hasDerivAt_negStandardGaussianPDFDiv_of_memIci hx ht)
      (fun t _ ↦ standardGaussianTailDerivativeIntegrandNonneg t)
      tendsto_negStandardGaussianPDFDivAtTop

/-- The Gaussian tail integral is dominated by the derivative integral,
since the remainder term `gaussianPDFReal 0 1 t / t ^ 2` is nonnegative. -/
private lemma standardGaussianTail_leDerivativeIntegral
    {x : ℝ} (hx : 0 < x) :
    (∫ t in Set.Ioi x, gaussianPDFReal 0 1 t) ≤
      ∫ t in Set.Ioi x, (gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2) := by
  have hφInt : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi x) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hderivInt :
      IntegrableOn
        (fun t : ℝ ↦ gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2)
        (Set.Ioi x) :=
    standardGaussianTailDerivativeIntegrandIntegrable hx
  refine setIntegral_mono_on hφInt hderivInt measurableSet_Ioi ?_
  intro t ht
  have hrem : 0 ≤ gaussianPDFReal 0 1 t / t ^ 2 := by
    exact div_nonneg (gaussianPDFReal_nonneg 0 1 t) (sq_nonneg _)
  linarith

/-- The derivative integrand is bounded by
`(1 + 1 / x ^ 2) * gaussianPDFReal 0 1 t` on `(x, ∞)`. -/
private lemma standardGaussianTailDerivativeIntegral_le_scaledTail
    {x : ℝ} (hx : 0 < x) :
    (∫ t in Set.Ioi x, (gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2)) ≤
      (1 + 1 / x ^ 2) * ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t := by
  have hφInt : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi x) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hderivInt :
      IntegrableOn
        (fun t : ℝ ↦ gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2)
        (Set.Ioi x) :=
    standardGaussianTailDerivativeIntegrandIntegrable hx
  have hscaledInt :
      IntegrableOn (fun t : ℝ ↦ (1 + 1 / x ^ 2) * gaussianPDFReal 0 1 t) (Set.Ioi x) :=
    hφInt.const_mul _
  calc
    ∫ t in Set.Ioi x, (gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2)
        ≤ ∫ t in Set.Ioi x, (1 + 1 / x ^ 2) * gaussianPDFReal 0 1 t := by
          refine setIntegral_mono_on hderivInt hscaledInt measurableSet_Ioi ?_
          intro t ht
          have hxt : x < t := ht
          have hsq : x ^ 2 ≤ t ^ 2 := by
            nlinarith [hx, hxt]
          have hle : 1 / t ^ 2 ≤ 1 / x ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
          have hφ : 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1 t
          have hrem :
              gaussianPDFReal 0 1 t / t ^ 2 ≤ (1 / x ^ 2) * gaussianPDFReal 0 1 t := by
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
              mul_le_mul_of_nonneg_right hle hφ
          calc
            gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2
                ≤ gaussianPDFReal 0 1 t + (1 / x ^ 2) * gaussianPDFReal 0 1 t := by
                  simpa [add_comm, add_left_comm, add_assoc] using
                    add_le_add_left hrem (gaussianPDFReal 0 1 t)
            _ = (1 + 1 / x ^ 2) * gaussianPDFReal 0 1 t := by
              ring
    _ = (1 + 1 / x ^ 2) * ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t := by
      simp [integral_const_mul]

/-- For `x > 0`, the Mills upper bound on the standard Gaussian mass of `[x, ∞)` is its
density at `x` divided by `x`. -/
theorem gaussianReal_Ici_le_pdf_div
    {x : ℝ} (hx : 0 < x) :
    (gaussianReal 0 1).real (Set.Ici x) ≤ gaussianPDFReal 0 1 x / x := by
  -- Proof comment: rewrite the tail as the density integral and compare it with the derivative
  -- integral, whose value is exact by the fundamental theorem of calculus.
  rw [gaussianRealRealIci_eq_tailIntegral x]
  calc
    ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t
        ≤ ∫ t in Set.Ioi x, (gaussianPDFReal 0 1 t + gaussianPDFReal 0 1 t / t ^ 2) :=
          standardGaussianTail_leDerivativeIntegral hx
    _ = gaussianPDFReal 0 1 x / x := standardGaussianTailDerivativeIntegral_eq hx

/-- For `x > 0`, the Mills lower bound on the standard Gaussian mass of `[x, ∞)` is its
density at `x` divided by `x + 1 / x`. -/
theorem pdf_div_add_inv_le_gaussianReal_Ici
    {x : ℝ} (hx : 0 < x) :
    gaussianPDFReal 0 1 x / (x + 1 / x) ≤ (gaussianReal 0 1).real (Set.Ici x) := by
  -- Proof comment: bound the derivative integral by `(1 + x⁻²)` times the tail, then solve for
  -- the tail integral.
  rw [gaussianRealRealIci_eq_tailIntegral x]
  have hxsum : 0 < x + 1 / x := by
    positivity
  have hstep :
      gaussianPDFReal 0 1 x / x ≤
        (1 + 1 / x ^ 2) * ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t := by
    simpa [standardGaussianTailDerivativeIntegral_eq hx] using
      standardGaussianTailDerivativeIntegral_le_scaledTail hx
  have hxcoeff : x * (1 + 1 / x ^ 2) = x + 1 / x := by
    field_simp [hx.ne']
  have hmain :
      gaussianPDFReal 0 1 x ≤ (x + 1 / x) * ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t := by
    calc
      gaussianPDFReal 0 1 x = x * (gaussianPDFReal 0 1 x / x) := by
        field_simp [hx.ne']
      _ ≤ x * ((1 + 1 / x ^ 2) * ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t) := by
        exact mul_le_mul_of_nonneg_left hstep hx.le
      _ = (x + 1 / x) * ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t := by
        rw [← mul_assoc, hxcoeff]
  exact (div_le_iff₀ hxsum).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmain)

namespace HasLaw

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For `x > 0`, the real-valued probability of `X ≥ x` under a standard Gaussian law
is at least the standard Gaussian density at `x` divided by `x + 1 / x`. -/
private lemma standardNormalTailLowerBound
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {x : ℝ} (hx : 0 < x) :
    gaussianPDFReal 0 1 x / (x + 1 / x) ≤ P.real (X ⁻¹' Set.Ici x) := by
  -- Proof comment: transfer the standard-Gaussian bound through the law of `X`.
  have hpreimage : P.real (X ⁻¹' Set.Ici x) = (gaussianReal 0 1).real (Set.Ici x) :=
    hX.measureReal_eq (p := fun t : ℝ ↦ x ≤ t) measurableSet_Ici
  rw [hpreimage]
  exact pdf_div_add_inv_le_gaussianReal_Ici hx

/-- For `x > 0`, the real-valued probability of `X ≥ x` under a standard Gaussian law
is at most the standard Gaussian density at `x` divided by `x`. -/
private lemma standardNormalTailUpperBound
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {x : ℝ} (hx : 0 < x) :
    P.real (X ⁻¹' Set.Ici x) ≤ gaussianPDFReal 0 1 x / x := by
  -- Proof comment: transfer the standard-Gaussian upper-tail bound through the law of `X`.
  have hpreimage : P.real (X ⁻¹' Set.Ici x) = (gaussianReal 0 1).real (Set.Ici x) :=
    hX.measureReal_eq (p := fun t : ℝ ↦ x ≤ t) measurableSet_Ici
  rw [hpreimage]
  exact gaussianReal_Ici_le_pdf_div hx

/-- If `X` has law `gaussianReal 0 1` under `P`, then for every `x > 0` the right
tail probability `P[X ≥ x]` is bounded between the standard Gaussian Mills lower and upper
bounds. -/
theorem standardNormal_tail_bounds
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {x : ℝ} (hx : 0 < x) :
    gaussianPDFReal 0 1 x / (x + 1 / x) ≤ P.real (X ⁻¹' Set.Ici x) ∧
      P.real (X ⁻¹' Set.Ici x) ≤ gaussianPDFReal 0 1 x / x := by
  -- Proof comment: combine the already established lower and upper tail estimates.
  constructor
  · exact standardNormalTailLowerBound hX hx
  · exact standardNormalTailUpperBound hX hx

end HasLaw

/-- For positive radius `r` and variance `ε`, the centered Gaussian mass of the two closed
tails at distance at least `r` is at most `2 * exp (-r^2 / (2ε))` by the Chernoff bound. -/
theorem gaussianReal_symmetricTail_real_le {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) :
    (gaussianReal 0 (Real.toNNReal ε)).real (Set.Iic (-r) ∪ Set.Ici r) ≤
      2 * Real.exp (-(r ^ 2) / (2 * ε)) := by
  have hIntRight :
      Integrable (fun x : ℝ ↦ Real.exp ((r / ε) * x)) (gaussianReal 0 (Real.toNNReal ε)) := by
    -- Proof comment: the Gaussian mgf is finite for every real parameter, so the positive-tail
    -- Chernoff bound is available at the optimizing slope `r / ε`.
    exact integrable_exp_mul_gaussianReal (r / ε)
  have hIntLeft :
      Integrable (fun x : ℝ ↦ Real.exp ((-r / ε) * x)) (gaussianReal 0 (Real.toNNReal ε)) := by
    -- Proof comment: the same mgf input controls the left tail after flipping the sign of the
    -- Chernoff parameter.
    exact integrable_exp_mul_gaussianReal (-r / ε)
  have hRight :
      (gaussianReal 0 (Real.toNNReal ε)).real (Set.Ici r) ≤
        Real.exp (-(r ^ 2) / (2 * ε)) := by
    have hChernoff :
        (gaussianReal 0 (Real.toNNReal ε)).real (Set.Ici r) ≤
          Real.exp (-(r / ε) * r) * mgf id (gaussianReal 0 (Real.toNNReal ε)) (r / ε) := by
      -- Proof comment: apply the standard upper-tail Chernoff estimate to the identity random
      -- variable under the Gaussian law.
      simpa [Set.Ici] using
        (measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 (Real.toNNReal ε)) (X := id)
          (t := r / ε) r (show 0 ≤ r / ε by positivity) hIntRight)
    have hεne : ε ≠ 0 := ne_of_gt hε
    calc
      (gaussianReal 0 (Real.toNNReal ε)).real (Set.Ici r) ≤
          Real.exp (-(r / ε) * r) * mgf id (gaussianReal 0 (Real.toNNReal ε)) (r / ε) :=
        hChernoff
      _ = Real.exp (-(r ^ 2) / (2 * ε)) := by
        -- Proof comment: the Gaussian mgf closes the optimized exponent exactly.
        rw [mgf_id_gaussianReal]
        simp only [neg_mul, zero_mul, Real.coe_toNNReal', zero_add]
        rw [max_eq_left hε.le]
        rw [← Real.exp_add]
        congr 1
        field_simp [hεne]
        ring
  have hLeft :
      (gaussianReal 0 (Real.toNNReal ε)).real (Set.Iic (-r)) ≤
        Real.exp (-(r ^ 2) / (2 * ε)) := by
    have hChernoff :
        (gaussianReal 0 (Real.toNNReal ε)).real (Set.Iic (-r)) ≤
          Real.exp (-(-r / ε) * (-r)) * mgf id (gaussianReal 0 (Real.toNNReal ε)) (-r / ε) := by
      -- Proof comment: apply the lower-tail Chernoff estimate with the negative optimizing slope.
      simpa [Set.Iic] using
        (measure_le_le_exp_mul_mgf (μ := gaussianReal 0 (Real.toNNReal ε)) (X := id)
          (t := -r / ε) (-r)
          (show -r / ε ≤ 0 by
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
          hIntLeft)
    have hεne : ε ≠ 0 := ne_of_gt hε
    calc
      (gaussianReal 0 (Real.toNNReal ε)).real (Set.Iic (-r)) ≤
          Real.exp (-(-r / ε) * (-r)) * mgf id (gaussianReal 0 (Real.toNNReal ε)) (-r / ε) :=
        hChernoff
      _ = Real.exp (-(r ^ 2) / (2 * ε)) := by
        -- Proof comment: the left-tail optimization gives the same quadratic exponent.
        rw [mgf_id_gaussianReal]
        simp only [mul_neg, neg_mul, neg_neg, zero_mul, Real.coe_toNNReal', zero_add]
        rw [max_eq_left hε.le]
        rw [← Real.exp_add]
        congr 1
        field_simp [hεne]
        ring
  calc
    (gaussianReal 0 (Real.toNNReal ε)).real (Set.Iic (-r) ∪ Set.Ici r) ≤
        (gaussianReal 0 (Real.toNNReal ε)).real (Set.Iic (-r)) +
          (gaussianReal 0 (Real.toNNReal ε)).real (Set.Ici r) :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-(r ^ 2) / (2 * ε)) + Real.exp (-(r ^ 2) / (2 * ε)) :=
      add_le_add hLeft hRight
    _ = 2 * Real.exp (-(r ^ 2) / (2 * ε)) := by ring

end ProbabilityTheory
