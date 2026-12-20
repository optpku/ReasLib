/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import ReasLib.MeasureTheory.Measure.Haar.LinearEquiv
import ReasLib.Analysis.SpecialFunctions.Pow.LocalIntegrability
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial distributions from sublevel volumes

The same power law for sublevel sets describes the norm in a real normed
space and the squared norm of a tuple of complex numbers. Its density yields
moments, including the locally integrable singular powers used in PDE.
-/

public section

open Set Metric Filter

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
  {n : ℕ} {C : ℝ}

/-- A power law for the volumes of strict sublevel sets determines the
pushforward measure. The constant is normalized to give the density directly. -/
theorem MeasurePreserving.of_volume_sublevel (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hn : 0 < n) (hC : 0 ≤ C)
    (h : ∀ r : ℝ, 0 < r → μ {x | f x < r} = ENNReal.ofReal (C * r ^ n / n)) :
    MeasurePreserving f μ ((volume.restrict (Ioi 0)).withDensity
      fun r => ENNReal.ofReal (C * r ^ (n - 1))) := by
  have hmap (r : ℝ) : μ.map f (Iio r) = ENNReal.ofReal (C * (max r 0) ^ n / n) := by
    rw [Measure.map_apply hf measurableSet_Iio]
    rcases le_or_gt r 0 with hr | hr
    · have he : f ⁻¹' Iio r = ∅ :=
        eq_empty_of_forall_notMem fun x hx => (hf₀ x).not_gt (lt_of_lt_of_le hx hr)
      simp [he, max_eq_right hr, zero_pow hn.ne']
    · rw [max_eq_left hr.le]
      exact h r hr
  refine ⟨hf, Measure.FiniteSpanningSetsIn.ext (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio
    ⟨(fun k : ℕ => Iio (k : ℝ)), fun k => ⟨_, rfl⟩, fun k => by rw [hmap]; exact ENNReal.ofReal_lt_top,
      iUnion_eq_univ_iff.mpr exists_nat_gt⟩ ?_⟩
  rintro _ ⟨r, rfl⟩
  rw [hmap, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
  rcases le_or_gt r 0 with hr | hr
  · simp [Ioo_eq_empty_of_le hr, max_eq_right hr, zero_pow hn.ne']
  rw [max_eq_left hr.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
        mul_nonneg hC (pow_nonneg hr.1.le _)), integral_const_mul,
    ← intervalIntegral.integral_of_le hr.le, integral_pow, Nat.sub_add_cancel hn]
  congr 1
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hn, zero_pow hn.ne']
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (ν : Measure E) [ν.IsAddHaarMeasure]

theorem _root_.Metric.ball_subset_ball_two_mul_of_mem {Y : Type*} [PseudoMetricSpace Y]
    {z y : Y} {r : ℝ} (hy : y ∈ ball z r) : ball z r ⊆ ball y (2 * r) := by
  apply ball_subset_ball'
  rw [two_mul, dist_comm]
  exact add_le_add_right (mem_ball.mp hy).le _

theorem Measure.addHaar_real_ball_of_nonneg (x : E) {r : ℝ} (hr : 0 ≤ r) :
    ν.real (ball x r) = r ^ Module.finrank ℝ E * ν.real (ball 0 1) := by
  rw [← ν.addHaar_real_closedBall_eq_addHaar_real_ball, ν.addHaar_real_closedBall x hr]

theorem Measure.measurePreserving_norm :
    MeasurePreserving (fun x : E => ‖x‖) ν ((volume.restrict (Ioi 0)).withDensity
      fun r => ENNReal.ofReal ((Module.finrank ℝ E : ℝ) *
        ν.real (ball 0 1) * r ^ (Module.finrank ℝ E - 1))) := by
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  refine MeasurePreserving.of_volume_sublevel measurable_norm norm_nonneg hn (by positivity) ?_
  intro r hr
  rw [← ball_zero_eq, ν.addHaar_ball 0 hr.le]
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := by positivity
  rw [mul_assoc, mul_div_cancel_left₀ _ hd, mul_comm, ENNReal.ofReal_mul (by positivity),
    Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- The radial power integral on a ball, with arbitrary Haar normalization. -/
theorem Measure.integral_norm_rpow_ball {p R : ℝ}
    (hp : -(Module.finrank ℝ E : ℝ) < p) (hR : 0 < R) :
    (∫ x in ball (0 : E) R, ‖x‖ ^ p ∂ν) = (Module.finrank ℝ E : ℝ) *
      ν.real (ball 0 1) * R ^ ((Module.finrank ℝ E : ℝ) + p) / ((Module.finrank ℝ E : ℝ) + p) := by
  let n := Module.finrank ℝ E
  let C := (n : ℝ) * ν.real (ball 0 1)
  have hn : 0 < n := Module.finrank_pos
  have hC : 0 ≤ C := by unfold C; positivity
  have hm := ν.measurePreserving_norm
  have he : (fun x : E => ‖x‖) ⁻¹' Iio R = ball 0 R := by ext; simp [mem_ball]
  rw [← he, ← setIntegral_map measurableSet_Iio
    ((measurable_id.pow_const p).aestronglyMeasurable (f := fun r : ℝ => r ^ p))
    hm.measurable.aemeasurable, hm.map_eq]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
  have hp' : 0 < (n : ℝ) + p := by dsimp only [n]; linarith
  calc
    _ = ∫ r in Ioo 0 R, C * r ^ ((n : ℝ) - 1 + p) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      change (ENNReal.ofReal (C * r ^ (n - 1))).toReal • r ^ p = _
      rw [ENNReal.toReal_ofReal (mul_nonneg hC (pow_nonneg hr.1.le _)), smul_eq_mul,
        Real.rpow_add hr.1, show (n : ℝ) - 1 = ↑(n - 1 : ℕ) by rw [Nat.cast_sub hn, Nat.cast_one], Real.rpow_natCast, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
        integral_rpow (Or.inl (by linarith : -1 < (n : ℝ) - 1 + p)),
        show (n : ℝ) - 1 + p + 1 = (n : ℝ) + p by ring, Real.zero_rpow hp'.ne', sub_zero,
        ← mul_div_assoc]

theorem Measure.integral_norm_sub_rpow_ball {p R : ℝ}
    (hp : -(Module.finrank ℝ E : ℝ) < p) (hR : 0 < R) (x : E) :
    (∫ y in ball x R, ‖x - y‖ ^ p ∂ν) = (Module.finrank ℝ E : ℝ) *
      ν.real (ball 0 1) * R ^ ((Module.finrank ℝ E : ℝ) + p) / ((Module.finrank ℝ E : ℝ) + p) := by
  rw [← ν.setIntegral_ball_add_left _ x]
  simpa only [sub_add_cancel_left, norm_neg] using ν.integral_norm_rpow_ball hp hR

omit [Nontrivial E] in
/-- A translated radial power is integrable on every bounded ball. -/
theorem Measure.integrableOn_norm_sub_rpow_ball {p : ℝ}
    (hp : -(Module.finrank ℝ E : ℝ) < p) (x z : E) (R : ℝ) :
    IntegrableOn (fun y => ‖x - y‖ ^ p) (ball z R) ν := by
  let r := R + dist z x
  suffices h : IntegrableOn (fun y => ‖x - y‖ ^ p) (ball x r) ν from
    h.mono_set (ball_subset_ball' le_rfl)
  have hm : Measurable (fun y => ‖x - y‖ ^ p) := by fun_prop
  apply ((ν.measurePreserving_add_left_ball x r).integrable_comp hm.aestronglyMeasurable).mp
  simpa only [IntegrableOn, Function.comp_def, sub_add_cancel_left, norm_neg] using
    ((locallyIntegrable_norm_rpow (μ := ν) hp).integrableOn_isCompact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

omit [Nontrivial E] in
theorem Measure.memLp_norm_sub_rpow_ball {p q : ℝ} (hq : 0 < q)
    (hp : -(Module.finrank ℝ E : ℝ) < p * q) (x z : E) (R : ℝ) :
    MemLp (fun y => ‖x - y‖ ^ p) (ENNReal.ofReal q) (ν.restrict (ball z R)) := by
  have hm : Measurable (fun y => ‖x - y‖ ^ p) := by fun_prop
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
  exact ν.integrableOn_norm_sub_rpow_ball hp x z R

/-- Comparison with a concentric ball containing the domain of integration. -/
theorem Measure.integral_norm_sub_rpow_ball_le {p R S : ℝ}
    (hp : -(Module.finrank ℝ E : ℝ) < p) (hS : 0 < S) {x z : E}
    (hsub : ball z R ⊆ ball x S) :
    (∫ y in ball z R, ‖x - y‖ ^ p ∂ν) ≤ (Module.finrank ℝ E : ℝ) *
      ν.real (ball 0 1) * S ^ ((Module.finrank ℝ E : ℝ) + p) / ((Module.finrank ℝ E : ℝ) + p) := by
  rw [← ν.integral_norm_sub_rpow_ball hp hS x]
  exact setIntegral_mono_set (ν.integrableOn_norm_sub_rpow_ball hp x x S)
    (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (Eventually.of_forall hsub)

end MeasureTheory

open MeasureTheory Fintype

/-- Squared radius on a finite tuple of complex numbers, with product
Lebesgue measure. No Euclidean norm instance on the function type is needed. -/
theorem Complex.measurePreserving_sum_norm_sq (ι : Type*) [Fintype ι] [Nonempty ι] :
    MeasurePreserving (fun x : ι → ℂ => ∑ i, ‖x i‖ ^ 2) volume
      ((volume.restrict (Ioi 0)).withDensity fun r =>
        ENNReal.ofReal (Real.pi ^ card ι / (card ι - 1).factorial * r ^ (card ι - 1))) := by
  refine MeasurePreserving.of_volume_sublevel (by fun_prop)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) card_pos (by positivity) ?_
  intro t ht
  have h := Complex.volume_sum_rpow_lt ι one_le_two (Real.sqrt t)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sqrt_lt_sqrt_iff_of_pos ht] at h
  rw [h, pow_mul, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ht.le,
    ← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul (by positivity)]
  norm_num [Real.Gamma_nat_eq_factorial]
  rw [← Nat.mul_factorial_pred (card_ne_zero (α := ι)), Nat.cast_mul]
  congr 1
  ring
