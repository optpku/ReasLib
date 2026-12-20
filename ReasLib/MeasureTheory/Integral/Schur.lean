/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Integral.PowerMean
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Schur's test for integral kernels

A weighted power mean controls a row of the kernel. Tonelli then integrates
the column bound. This gives an estimate for every finite exponent at least
one, even when the input power integral is infinite.
-/

public section

namespace MeasureTheory

open scoped ENNReal
open Function Filter

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {p : ℝ}

/-- Integral Cauchy–Schwarz from a pointwise quadratic bound. The integrand
need not be measurable, and both comparison functions may vanish. -/
theorem norm_integral_sq_le_integral_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → ℝ} {h : X → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) (hh : ∀ᵐ x ∂μ, ‖h x‖ ^ 2 ≤ f x * g x) :
    ‖∫ x, h x ∂μ‖ ^ 2 ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (integral_nonneg_of_ae hf₀) (integral_nonneg_of_ae hg₀))).mp
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (integral_nonneg_of_ae hf₀),
    ofReal_integral_eq_lintegral_ofReal hf hf₀, ofReal_integral_eq_lintegral_ofReal hg hg₀]
  refine (pow_le_pow_left₀ zero_le (enorm_integral_le_lintegral_enorm h) 2).trans
    (sq_lintegral_le_mul hf.aemeasurable.ennreal_ofReal hg.aemeasurable.ennreal_ofReal ?_)
  filter_upwards [hf₀, hh] with x hx hle
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul hx] using
    ENNReal.ofReal_le_ofReal hle

/-- Weighted Cauchy–Schwarz for a real function with finite weighted second moment. -/
theorem integral_mul_sq_le {w f : X → ℝ} (hw : Integrable w μ)
    (hw₀ : 0 ≤ᵐ[μ] w) (hf : Integrable (fun x => w x * f x ^ 2) μ) :
    (∫ x, w x * f x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * ∫ x, w x * f x ^ 2 ∂μ := by
  rw [← sq_abs, ← Real.norm_eq_abs]
  refine norm_integral_sq_le_integral_mul hw hf hw₀ ?_ ?_
  · filter_upwards [hw₀] with x hx using mul_nonneg hx (sq_nonneg _)
  · exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs, sq_abs, mul_pow, sq, mul_assoc]

variable [SFinite μ] [SFinite ν] {K : X → Y → ℝ≥0∞} {A B : ℝ≥0∞}

/-- The two-sided Schur estimate in power form with separate row and column
bounds. The output can be any function dominated by the kernel integral. -/
theorem lintegral_rpow_le_of_schur (hp : 1 ≤ p) (hK : Measurable (uncurry K))
    (hr : ∀ᵐ x ∂μ, ∫⁻ y, K x y ∂ν ≤ A) (hc : ∀ᵐ y ∂ν, ∫⁻ x, K x y ∂μ ≤ B)
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (hg : AEMeasurable g ν)
    (h : ∀ᵐ x ∂μ, f x ≤ ∫⁻ y, g y * K x y ∂ν) :
    (∫⁻ x, f x ^ p ∂μ) ≤ A ^ (p - 1) * B * ∫⁻ y, g y ^ p ∂ν := by
  have hG : AEMeasurable (uncurry (fun x y => g y ^ p * K x y)) (μ.prod ν) :=
    (hg.pow_const p).comp_snd.mul hK.aemeasurable
  calc
    _ ≤ ∫⁻ x, A ^ (p - 1) * (∫⁻ y, g y ^ p * K x y ∂ν) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h, hr] with x hx hrow
      have hxK : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
      exact (ENNReal.rpow_le_rpow hx (zero_le_one.trans hp)).trans
        ((lintegral_mul_rpow_le hp hg hxK.aemeasurable).trans
          (mul_le_mul_left (ENNReal.rpow_le_rpow hrow (sub_nonneg.mpr hp)) _))
    _ = A ^ (p - 1) * ∫⁻ y, g y ^ p * (∫⁻ x, K x y ∂μ) ∂ν := by
      rw [lintegral_const_mul'' _ hG.lintegral_prod_right, lintegral_lintegral_swap hG]
      congr 1
      apply lintegral_congr
      intro y
      exact lintegral_const_mul _ (hK.comp (measurable_id.prodMk measurable_const))
    _ ≤ A ^ (p - 1) * ∫⁻ y, g y ^ p * B ∂ν := by
      gcongr _ * ?_
      exact lintegral_mono_ae (hc.mono fun y hy => by gcongr)
    _ = _ := by rw [lintegral_mul_const'' _ (hg.pow_const p), mul_left_comm, mul_comm, mul_assoc]

/-- Schur's test with a common bound on row and column integrals. -/
theorem eLpNorm_le_of_schur {E F : Type*} [TopologicalSpace E] [ENorm E]
    [TopologicalSpace F] [ContinuousENorm F]
    {f : X → E} {g : Y → F} (hp : 1 ≤ p) (hK : Measurable (uncurry K))
    (hr : ∀ᵐ x ∂μ, ∫⁻ y, K x y ∂ν ≤ A) (hc : ∀ᵐ y ∂ν, ∫⁻ x, K x y ∂μ ≤ A)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ∫⁻ y, ‖g y‖ₑ * K x y ∂ν) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ A * eLpNorm g (ENNReal.ofReal p) ν := by
  have hp₀ := zero_lt_one.trans_le hp
  have hle := lintegral_rpow_le_of_schur (f := fun x => ‖f x‖ₑ) hp hK hr hc hg.enorm h
  have he : A ^ (p - 1) * A = A ^ p := by
    simpa only [sub_add_cancel, ENNReal.rpow_one] using
      (ENNReal.rpow_add_of_nonneg (x := A) (p - 1) 1 (sub_nonneg.mpr hp) zero_le_one).symm
  rw [he] at hle
  have hh := eLpNorm_le_mul_of_lintegral_rpow_le_mul
    (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top hf hg (c := A ^ p)
    (by rwa [ENNReal.toReal_ofReal hp₀.le])
  rwa [ENNReal.toReal_ofReal hp₀.le, ← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hp₀.ne',
    ENNReal.rpow_one] at hh

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : X → Y → ℝ} {f : Y → E} {C : ℝ}

/-- A real integral kernel with uniformly bounded row and column masses acts
on vector-valued Lᵖ with the same bound. -/
theorem eLpNorm_integral_le_of_schur (hp : 1 ≤ p) (hk : Measurable (uncurry k))
    (hk₀ : ∀ x y, 0 ≤ k x y)
    (hr : ∀ᵐ x ∂μ, Integrable (k x) ν ∧ (∫ y, k x y ∂ν) ≤ C)
    (hc : ∀ᵐ y ∂ν, Integrable (fun x => k x y) μ ∧ (∫ x, k x y ∂μ) ≤ C)
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm (fun x => ∫ y, k x y • f y ∂ν) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) ν := by
  have hm : AEStronglyMeasurable (fun z : X × Y => k z.1 z.2 • f z.2) (μ.prod ν) :=
    hk.aestronglyMeasurable.smul hf.comp_snd
  refine eLpNorm_le_of_schur (K := fun x y => ENNReal.ofReal (k x y))
    hp hk.ennreal_ofReal ?_ ?_ hm.integral_prod_right' hf ?_
  · filter_upwards [hr] with x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hx.1 (Eventually.of_forall (hk₀ x))]
    exact ENNReal.ofReal_le_ofReal hx.2
  · filter_upwards [hc] with y hy
    rw [← ofReal_integral_eq_lintegral_ofReal hy.1 (Eventually.of_forall fun x => hk₀ x y)]
    exact ENNReal.ofReal_le_ofReal hy.2
  · refine Eventually.of_forall fun x => (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    apply lintegral_congr
    intro y
    rw [enorm_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hk₀ x y), mul_comm]

theorem MemLp.integral_norm_sq_le_of_schur (hf : MemLp f 2 ν) (hC : 0 ≤ C)
    (hk : Measurable (uncurry k)) (hk₀ : ∀ x y, 0 ≤ k x y)
    (hr : ∀ᵐ x ∂μ, Integrable (k x) ν ∧ (∫ y, k x y ∂ν) ≤ C)
    (hc : ∀ᵐ y ∂ν, Integrable (fun x => k x y) μ ∧ (∫ x, k x y ∂μ) ≤ C) :
    (∫ x, ‖∫ y, k x y • f y ∂ν‖ ^ 2 ∂μ) ≤ C ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂ν := by
  have h := eLpNorm_integral_le_of_schur (by norm_num : (1 : ℝ) ≤ 2)
    hk hk₀ hr hc hf.aestronglyMeasurable
  norm_num at h
  have hi : MemLp (fun x => ∫ y, k x y • f y ∂ν) 2 μ :=
    h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  have hh := pow_le_pow_left₀ zero_le h 2
  rw [hi.eLpNorm_two_pow_two_eq_ofReal_integral_norm_sq, mul_pow,
    hf.eLpNorm_two_pow_two_eq_ofReal_integral_norm_sq, ← ENNReal.ofReal_pow hC,
    ← ENNReal.ofReal_mul (sq_nonneg C)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _))).mp hh

end Integral

end MeasureTheory
