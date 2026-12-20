/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Exponential
public import ReasLib.Probability.Moments.MGF
public import Mathlib.Probability.Moments.ComplexMGF

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment-generating functions of the exponential law

For an exponential law of positive rate `θ`, the moment-generating
function is `θ / (θ - t)` for real tilts `t < θ`. The extended
logarithmic function is the logarithm of this expression on that
interval and is infinite for `t ≥ θ`, where the exponential moment
diverges. The complex moment-generating function has the same rational
formula on the half-plane `Re z < θ`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-- The exponential law with positive rate `θ` has moment-generating function
`θ / (θ - t)` at every tilt `t < θ`, by integrating its density on the positive half-line. -/
theorem mgf_id_expMeasure (θ : ℝ) (hθ : 0 < θ) {t : ℝ} (ht : t < θ) :
    mgf id (expMeasure θ) t = θ / (θ - t) := by
  have hneg : t - θ < 0 := sub_lt_zero.mpr ht
  rw [mgf, integral_expMeasure_eq_integral_density hθ]
  calc
    ∫ x, exponentialPDFReal θ x * Real.exp (t * x)
        = ∫ x, Set.indicator (Set.Ici (0 : ℝ))
            (fun y : ℝ ↦ θ * Real.exp ((t - θ) * y)) x := by
            refine integral_congr_ae ?_
            filter_upwards with x
            by_cases hx : 0 ≤ x
            · calc
                exponentialPDFReal θ x * Real.exp (t * x)
                    = (θ * Real.exp (-(θ * x))) * Real.exp (t * x) := by
                        simp [exponentialPDFReal, gammaPDFReal, hx, Real.Gamma_one]
                _ = θ * Real.exp ((t - θ) * x) := by
                        rw [mul_assoc, ← Real.exp_add]
                        congr 2
                        ring
                _ = Set.indicator (Set.Ici (0 : ℝ))
                      (fun y : ℝ ↦ θ * Real.exp ((t - θ) * y)) x := by
                        simp [hx]
            · simp [exponentialPDFReal, gammaPDFReal, hx]
    _ = ∫ x in Set.Ici (0 : ℝ), θ * Real.exp ((t - θ) * x) := by
          rw [integral_indicator measurableSet_Ici]
    _ = ∫ x in Set.Ioi (0 : ℝ), θ * Real.exp ((t - θ) * x) := by
          rw [integral_Ici_eq_integral_Ioi]
    _ = θ * ∫ x in Set.Ioi (0 : ℝ), Real.exp ((t - θ) * x) := by
          rw [integral_const_mul]
    _ = θ * (-(Real.exp ((t - θ) * 0)) / (t - θ)) := by
          rw [integral_exp_mul_Ioi hneg 0]
    _ = θ / (θ - t) := by
          have hdiv : -(Real.exp ((t - θ) * 0)) / (t - θ) = 1 / (θ - t) := by
            rw [mul_zero, Real.exp_zero]
            rw [show θ - t = -(t - θ) by ring]
            rw [div_neg, neg_div]
          rw [hdiv, mul_one_div]

/-- For the exponential law with positive rate `θ`, the exponential moment at tilt `θ` diverges. -/
private theorem expMeasure_boundary_not_mem_integrableExpSet (θ : ℝ) (hθ : 0 < θ) :
    θ ∉ integrableExpSet id (expMeasure θ) := by
  intro hθ_mem
  have hDensityInt :
      Integrable (fun x : ℝ ↦ Real.exp (θ * x) * (gammaPDF 1 θ x).toReal) volume := by
    rw [expMeasure, gammaMeasure] at hθ_mem
    exact
      (integrable_withDensity_iff (μ := volume)
        (f := gammaPDF 1 θ)
        (hf := (measurable_gammaPDFReal 1 θ).ennreal_ofReal)
        (hflt := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).1 hθ_mem
  have hIndicatorInt : Integrable (Set.indicator (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ θ)) volume := by
    refine hDensityInt.congr ?_
    filter_upwards with x
    by_cases hx : 0 ≤ x
    · have hpdf : (gammaPDF 1 θ x).toReal = θ * Real.exp (-(θ * x)) := by
        rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one hθ x)]
        simp [gammaPDFReal, hx, Real.Gamma_one]
      rw [hpdf]
      calc
        Real.exp (θ * x) * (θ * Real.exp (-(θ * x)))
            = θ * (Real.exp (θ * x) * Real.exp (-(θ * x))) := by ring
        _ = θ * Real.exp 0 := by
              rw [← Real.exp_add, add_neg_cancel]
        _ = Set.indicator (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ θ) x := by
              simp [hx]
    · simp [gammaPDF, gammaPDFReal, hx]
  have hConstInt : IntegrableOn (fun _ : ℝ ↦ θ) (Set.Ici (0 : ℝ)) volume := by
    simpa [integrable_indicator_iff measurableSet_Ici] using hIndicatorInt
  have hFinite : volume (Set.Ici (0 : ℝ)) < ∞ := by
    have hConstIff :=
      (integrableOn_const_iff (show ‖θ‖ₑ ≠ ∞ by finiteness)
        (μ := volume) (s := Set.Ici (0 : ℝ)) (C := θ)).1 hConstInt
    rcases hConstIff with hzero | hfinite
    · exact (hθ.ne' <| by simpa using hzero).elim
    · exact hfinite
  simp [Real.volume_Ici] at hFinite

/-- For the exponential law with positive rate `θ`, exponential moments diverge at every
tilt `t ≥ θ`. -/
theorem not_mem_integrableExpSet_id_expMeasure_of_ge
    (θ : ℝ) (hθ : 0 < θ) {t : ℝ} (ht : θ ≤ t) :
    t ∉ integrableExpSet id (expMeasure θ) := by
  by_cases hteq : t = θ
  · simpa [hteq] using expMeasure_boundary_not_mem_integrableExpSet θ hθ
  intro ht_mem
  have hfinite : IsFiniteMeasure (expMeasure θ) :=
    ⟨by rw [(isProbabilityMeasure_expMeasure hθ).measure_univ]; exact ENNReal.one_lt_top⟩
  have hzero_mem : (0 : ℝ) ∈ integrableExpSet id (expMeasure θ) := by
    change Integrable (fun x : ℝ ↦ Real.exp (0 * id x)) (expMeasure θ)
    simpa only [zero_mul, Real.exp_zero] using
      (integrable_const_iff (μ := expMeasure θ) (c := (1 : ℝ))).2 (Or.inr hfinite)
  have hconv : Convex ℝ (integrableExpSet id (expMeasure θ)) := convex_integrableExpSet
  have ht_pos : 0 < t := lt_of_lt_of_le hθ ht
  have hratio_nonneg : 0 ≤ θ / t := by positivity
  have hratio_sub_nonneg : 0 ≤ 1 - θ / t := by
    have hratio_le_one : θ / t ≤ 1 := (div_le_iff₀ ht_pos).2 (by simpa using ht)
    linarith
  have htheta_mem' :
      (θ / t) • t + (1 - θ / t) • (0 : ℝ) ∈ integrableExpSet id (expMeasure θ) :=
    hconv ht_mem hzero_mem hratio_nonneg hratio_sub_nonneg (by ring)
  have hrepr : (θ / t) • t + (1 - θ / t) • (0 : ℝ) = θ := by
    have hmul : (θ / t) * t = θ := by
      field_simp [ht_pos.ne']
    calc
      (θ / t) • t + (1 - θ / t) • (0 : ℝ) = (θ / t) * t + (1 - θ / t) * 0 := by
        simp [smul_eq_mul]
      _ = θ := by simp [hmul]
  have htheta_mem : θ ∈ integrableExpSet id (expMeasure θ) := by
    rwa [hrepr] at htheta_mem'
  exact expMeasure_boundary_not_mem_integrableExpSet θ hθ htheta_mem

/-- For the exponential law with positive rate `θ`, the extended log-moment-generating
function at `t < θ` is the logarithm of the finite exponential moment `θ / (θ - t)`. -/
theorem extendedLogMomentGeneratingFunction_id_expMeasure_of_lt
    {θ t : ℝ} (hθ : 0 < θ) (ht : t < θ) :
    Λ(id; expMeasure θ) t = Real.log (θ / (θ - t)) := by
  have hmgf : mgf id (expMeasure θ) t = θ / (θ - t) :=
    mgf_id_expMeasure θ hθ ht
  have hmgf_pos : 0 < mgf id (expMeasure θ) t := by
    rw [hmgf]
    exact div_pos hθ (sub_pos.mpr ht)
  have ht_mem : t ∈ integrableExpSet id (expMeasure θ) := by
    by_contra ht_not_mem
    exact hmgf_pos.ne' (mgf_undef (X := id) (μ := expMeasure θ) (t := t) ht_not_mem)
  calc
    Λ(id; expMeasure θ) t = (cgf id (expMeasure θ) t : EReal) := by
      simpa using
        extendedLogMomentGeneratingFunction_eq_cgf_of_mem_integrableExpSet
          id (expMeasure θ) ht_mem
    _ = Real.log (θ / (θ - t)) := by
      rw [cgf, hmgf]

/-- For the exponential law with positive rate `θ`, the extended log-moment-generating
function takes value `⊤` at every tilt `t ≥ θ`, where the exponential moment diverges. -/
theorem extendedLogMomentGeneratingFunction_id_expMeasure_of_ge
    {θ t : ℝ} (hθ : 0 < θ) (ht : θ ≤ t) :
    Λ(id; expMeasure θ) t = ⊤ := by
  simpa using
    extendedLogMomentGeneratingFunction_eq_top_of_not_mem_integrableExpSet
      id (expMeasure θ) (not_mem_integrableExpSet_id_expMeasure_of_ge θ hθ ht)

/-- Integrating a complex-valued function against the positive-rate exponential law is
equivalent to integrating it against Lebesgue measure after multiplying by the density. -/
private theorem integralExpMeasure_eq_integral_density {θ : ℝ} (hθ : 0 < θ) {f : ℝ → ℂ} :
    ∫ x, f x ∂expMeasure θ = ∫ x, (exponentialPDFReal θ x : ℂ) * f x := by
  -- Proof comment: expand `expMeasure` as a `withDensity` measure and rewrite the density as a
  -- complex-valued scalar multiplier.
  rw [expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul (μ := volume) (f := gammaPDF 1 θ)
      (measurable_gammaPDFReal 1 θ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [gammaPDF, exponentialPDFReal, gammaPDFReal_nonneg zero_lt_one hθ x]

/-- The exponential density multiplied by the complex exponential kernel equals
the shifted kernel on the nonnegative half-line and vanishes on its complement. -/
private lemma expMeasureDensityKernel_eq_indicator (θ : ℝ) (z : ℂ) (x : ℝ) :
    (exponentialPDFReal θ x : ℂ) * Complex.exp (z * x) =
      Set.indicator (Set.Ici (0 : ℝ))
        (fun y : ℝ ↦ (θ : ℂ) * Complex.exp ((z - θ) * y)) x := by
  by_cases hx : 0 ≤ x
  · -- Proof comment: on the support, merge the density and exponential factor into one exponent.
    calc
      (exponentialPDFReal θ x : ℂ) * Complex.exp (z * x)
          = (((θ : ℂ) * Complex.exp (-((θ : ℂ) * x))) * Complex.exp (z * x)) := by
              simp [exponentialPDFReal, gammaPDFReal, hx, Real.Gamma_one]
      _ = (θ : ℂ) * Complex.exp ((z - θ) * x) := by
            rw [mul_assoc, ← Complex.exp_add]
            congr 1
            ring
      _ = Set.indicator (Set.Ici (0 : ℝ))
            (fun y : ℝ ↦ (θ : ℂ) * Complex.exp ((z - θ) * y)) x := by
            simp [hx]
  · -- Proof comment: off the support `Ici 0`, the exponential density vanishes identically.
    calc
      (exponentialPDFReal θ x : ℂ) * Complex.exp (z * x) = 0 := by
          simp [exponentialPDFReal, gammaPDFReal, hx, Real.Gamma_one]
      _ = Set.indicator (Set.Ici (0 : ℝ))
            (fun y : ℝ ↦ (θ : ℂ) * Complex.exp ((z - θ) * y)) x := by
            simp [hx]

/-- For the exponential law of positive rate `θ`, the complex moment-generating
function equals `θ / (θ - z)` on the half-plane `Re z < θ`. -/
theorem complexMGF_id_expMeasure (θ : ℝ) (hθ : 0 < θ) {z : ℂ} (hz : z.re < θ) :
    complexMGF id (expMeasure θ) z = (θ : ℂ) / ((θ : ℂ) - z) := by
  have hneg : (z - θ).re < 0 := by
    simpa [Complex.sub_re] using sub_lt_zero.mpr hz
  rw [ProbabilityTheory.complexMGF, integralExpMeasure_eq_integral_density hθ]
  calc
    ∫ x, (exponentialPDFReal θ x : ℂ) * Complex.exp (z * x)
        = ∫ x,
            Set.indicator (Set.Ici (0 : ℝ))
              (fun y : ℝ ↦ (θ : ℂ) * Complex.exp ((z - θ) * y)) x := by
            -- Proof comment: rewrite the density kernel into the `Ici`-indicator normal form.
            refine integral_congr_ae ?_
            filter_upwards with x
            exact expMeasureDensityKernel_eq_indicator θ z x
    _ = ∫ x in Set.Ici (0 : ℝ), (θ : ℂ) * Complex.exp ((z - θ) * x) := by
          rw [integral_indicator measurableSet_Ici]
    _ = ∫ x in Set.Ioi (0 : ℝ), (θ : ℂ) * Complex.exp ((z - θ) * x) := by
          rw [integral_Ici_eq_integral_Ioi]
    _ = (θ : ℂ) * ∫ x in Set.Ioi (0 : ℝ), Complex.exp ((z - θ) * x) := by
          simpa using
            (integral_const_mul (μ := volume.restrict (Set.Ioi (0 : ℝ))) (θ : ℂ)
              (fun x : ℝ ↦ Complex.exp ((z - θ) * x)))
    _ = (θ : ℂ) * (-Complex.exp ((z - θ) * 0) / (z - θ)) := by
          simpa using congrArg ((θ : ℂ) * ·) (integral_exp_mul_complex_Ioi hneg 0)
    _ = (θ : ℂ) / ((θ : ℂ) - z) := by
          -- Proof comment: the improper integral contributes exactly the reciprocal
          -- `1 / (θ - z)` after the explicit sign normalization.
          rw [mul_zero, Complex.exp_zero, neg_div, ← div_neg, neg_sub, mul_one_div]

end ProbabilityTheory
