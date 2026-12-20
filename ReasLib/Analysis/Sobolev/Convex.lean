/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Sobolev.Translation
public import ReasLib.MeasureTheory.Integral.PowerMean
public import ReasLib.MeasureTheory.Measure.Haar.LineMap
public import ReasLib.MeasureTheory.Function.L2
public import ReasLib.MeasureTheory.Function.LpSeminorm.Power
public import ReasLib.MeasureTheory.Function.LpSeminorm.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Poincaré inequalities on bounded convex sets

Integrate the fundamental theorem of calculus along chords. Choosing the
endpoint with the larger coefficient gives a dimension factor independent
of the volume and the shape of the domain. In a Hilbert space the variance
identity halves the squared estimate.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : E → F}

theorem ContDiff.norm_sub_rpow_le_integral_lineMap (hu : ContDiff ℝ 1 u)
    {p : ℝ} (hp : 1 ≤ p) (x y : E) :
    ‖u x - u y‖ ^ p ≤ ‖x - y‖ ^ p *
      ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (AffineMap.lineMap x y t)‖ ^ p := by
  let τ := volume.restrict (Icc (0 : ℝ) 1)
  let v := fun t : ℝ => fderiv ℝ u (AffineMap.lineMap x y t) (y - x)
  have hγ : Continuous (fun t : ℝ => AffineMap.lineMap x y t) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hd := (hu.continuous_fderiv one_ne_zero).comp hγ
  have hv : Continuous v := hd.clm_apply continuous_const
  have hp' := zero_le_one.trans hp
  have hi := (hv.norm.rpow_const (fun _ => Or.inr hp')).integrableOn_Icc
    (a := 0) (b := 1) (μ := volume)
  have he : (∫ t, v t ∂τ) = u y - u x := by
    unfold τ
    rw [integral_Icc_eq_integral_Ioc]
    simpa only [v, AffineMap.lineMap_apply_module', add_comm (_ • _) x, add_sub_cancel] using
      (hu.sub_eq_integral_fderiv_segment x (y - x)).symm
  rw [norm_sub_rev (u x), ← he, ← integral_const_mul]
  have hτ : τ.real univ = 1 := by simp [τ, Measure.real]
  have h := norm_integral_rpow_le hp hv.aestronglyMeasurable hi
  rw [show (volume.restrict (Icc (0 : ℝ) 1)).real univ = 1 from hτ, Real.one_rpow, one_mul] at h
  refine h.trans (integral_mono hi
    ((hd.norm.rpow_const (fun _ => Or.inr hp')).integrableOn_Icc.const_mul _) (fun t => ?_))
  dsimp only [v, Function.comp_apply]
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp'
  rw [mul_comm, norm_sub_rev x]
  exact ContinuousLinearMap.le_opNorm _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E} {D : ℝ}

local notation "dim" => Module.finrank ℝ E

/-- Pairwise oscillation estimate, including the endpoint exponent one. -/
theorem ContDiff.integral_integral_norm_sub_rpow_le_of_convex (hu : ContDiff ℝ 1 u)
    (hs : MeasurableSet s) (hb : Bornology.IsBounded s) (hc : Convex ℝ s)
    (hD : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) {p : ℝ} (hp : 1 ≤ p) :
    (∫ x in s, ∫ y in s, ‖u x - u y‖ ^ p ∂μ ∂μ) ≤
      lineMapIntegralFactor dim * D ^ p * μ.real s * ∫ z in s, ‖fderiv ℝ u z‖ ^ p ∂μ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hD₀ := (norm_nonneg _).trans (hD a ha a ha)
  have hp' := zero_le_one.trans hp
  let f := fun z => ‖fderiv ℝ u z‖ ^ p
  have hf : Continuous f :=
    (hu.continuous_fderiv one_ne_zero).norm.rpow_const (fun _ => Or.inr hp')
  let H := fun q : (E × E) × ℝ => f (AffineMap.lineMap q.1.1 q.1.2 q.2)
  have hH : Continuous H := by
    simp only [H, AffineMap.lineMap_apply_module]
    fun_prop
  let ν := μ.restrict s
  have hi : Integrable H ((ν.prod ν).prod (volume.restrict (Icc 0 1))) := by
    unfold ν
    rw [Measure.prod_restrict s s]
    exact hH.integrable_prod_restrict_of_isBounded (hb.prod hb) isCompact_Icc.isBounded
  have hcont : Continuous (fun z : E × E => ‖u z.1 - u z.2‖ ^ p) :=
    ((hu.continuous.comp continuous_fst).sub
      (hu.continuous.comp continuous_snd)).norm.rpow_const (fun _ => Or.inr hp')
  rw [← integral_prod _ (hcont.integrable_prod_restrict_of_isBounded hb hb)]
  refine (integral_mono_ae (hcont.integrable_prod_restrict_of_isBounded hb hb)
    (hi.integral_prod_left.const_mul (D ^ p)) ?_).trans ?_
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hs.prod hs)] with z hz
    exact (hu.norm_sub_rpow_le_integral_lineMap hp z.1 z.2).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
        (hD z.1 hz.1 z.2 hz.2) hp') (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _))
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (μ.integral_prod_lineMap_le hs hb hc hf
      (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg hD₀ p)).trans_eq ?_
    unfold f
    ring

/-- The shape-independent power estimate for the deviation from the mean. -/
theorem ContDiff.integral_norm_sub_average_rpow_le_of_convex (hu : ContDiff ℝ 1 u)
    (hs : MeasurableSet s) (hb : Bornology.IsBounded s) (hc : Convex ℝ s)
    (hD : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) {p : ℝ} (hp : 1 ≤ p) :
    (∫ x in s, ‖u x - ⨍ y in s, u y ∂μ‖ ^ p ∂μ) ≤
      lineMapIntegralFactor dim * D ^ p * ∫ z in s, ‖fderiv ℝ u z‖ ^ p ∂μ := by
  by_cases h₀ : μ s = 0
  · simp [Measure.restrict_eq_zero.mpr h₀]
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hμ : 0 < μ.real s := ENNReal.toReal_pos h₀ hb.measure_lt_top.ne
  have hp' := zero_le_one.trans hp
  have hpair := hu.integral_integral_norm_sub_rpow_le_of_convex μ hs hb hc hD hp
  have hint := hu.continuous.integrableOn_of_isBounded (μ := μ) hb
  let ν := μ.restrict s
  have hmean (x : E) : ‖u x - ⨍ y, u y ∂ν‖ ^ p ≤
      (μ.real s)⁻¹ * ∫ y, ‖u x - u y‖ ^ p ∂ν := by
    have hv : Continuous (fun y => u x - u y) := continuous_const.sub hu.continuous
    exact hint.norm_sub_setAverage_rpow_le hμ (u x) hp
      ((hv.norm.rpow_const (fun _ => Or.inr hp')).integrableOn_of_isBounded hb)
  have hc' : Continuous (fun z : E × E => ‖u z.1 - u z.2‖ ^ p) :=
    ((hu.continuous.comp continuous_fst).sub
      (hu.continuous.comp continuous_snd)).norm.rpow_const (fun _ => Or.inr hp')
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    ((hc'.integrable_prod_restrict_of_isBounded hb hb).integral_prod_left.const_mul _)
    (ae_of_all _ hmean)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hpair (inv_nonneg.mpr hμ.le)).trans_eq ?_
  field_simp

/-- A dimension factor raised to the reciprocal exponent controls the
Poincaré constant on any bounded convex set, independently of its shape. -/
theorem ContDiff.eLpNorm_sub_average_le_of_convex (hu : ContDiff ℝ 1 u)
    (hs : MeasurableSet s) (hb : Bornology.IsBounded s) (hc : Convex ℝ s)
    (hD₀ : 0 ≤ D) (hD : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => u x - ⨍ y in s, u y ∂μ) (ENNReal.ofReal p) (μ.restrict s) ≤
      ENNReal.ofReal (lineMapIntegralFactor dim ^ p⁻¹ * D) *
        eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (μ.restrict s) := by
  have hp₀ := zero_lt_one.trans_le hp
  have h := ((hu.continuous.sub continuous_const).memLp_of_isBounded hb _)
    |>.eLpNorm_le_mul_of_integral_rpow_le
      ((hu.continuous_fderiv (by simp)).memLp_of_isBounded hb _) hp₀
        (mul_nonneg (lineMapIntegralFactor_nonneg dim) (Real.rpow_nonneg hD₀ p))
        (hu.integral_norm_sub_average_rpow_le_of_convex μ hs hb hc hD hp)
  rwa [Real.mul_rpow (lineMapIntegralFactor_nonneg dim) (Real.rpow_nonneg hD₀ _),
    Real.rpow_rpow_inv hD₀ hp₀.ne'] at h

/-- Pairwise energy estimate on a convex domain. -/
theorem ContDiff.integral_integral_norm_sub_sq_le_of_convex (hu : ContDiff ℝ 1 u)
    (hs : MeasurableSet s) (hb : Bornology.IsBounded s) (hc : Convex ℝ s)
    (hD : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) :
    (∫ x in s, ∫ y in s, ‖u x - u y‖ ^ 2 ∂μ ∂μ) ≤
      lineMapIntegralFactor dim * D ^ 2 * μ.real s * ∫ z in s, ‖fderiv ℝ u z‖ ^ 2 ∂μ := by
  simpa only [Real.rpow_two] using hu.integral_integral_norm_sub_rpow_le_of_convex μ
    hs hb hc hD (by norm_num : (1 : ℝ) ≤ 2)

/-- For Hilbert targets the variance identity halves the squared constant. -/
theorem ContDiff.integral_norm_sub_average_sq_le_of_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {v : E → H}
    (hv : ContDiff ℝ 1 v) (hs : MeasurableSet s) (hb : Bornology.IsBounded s) (hc : Convex ℝ s)
    (hD : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) :
    (∫ x in s, ‖v x - ⨍ y in s, v y ∂μ‖ ^ 2 ∂μ) ≤
      lineMapIntegralFactor dim / 2 * D ^ 2 * ∫ z in s, ‖fderiv ℝ v z‖ ^ 2 ∂μ := by
  by_cases h₀ : μ s = 0
  · simp [Measure.restrict_eq_zero.mpr h₀]
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hμ : 0 < μ.real s := ENNReal.toReal_pos h₀ hb.measure_lt_top.ne
  have hm : MemLp v 2 (μ.restrict s) := hv.continuous.memLp_of_isBounded hb _
  have h := hv.integral_integral_norm_sub_sq_le_of_convex μ hs hb hc hD
  rw [hm.integral_integral_norm_sub_sq, measureReal_restrict_apply_univ] at h
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) hμ)
  exact h.trans_eq (by ring)
