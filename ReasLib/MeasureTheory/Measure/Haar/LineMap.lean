/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Measure.Haar.LinearEquiv
public import ReasLib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Integration along chords of convex domains

At time `t`, change variables in the endpoint whose coefficient is larger.
The bound keeps the dependence on `t` so that it can be integrated in time.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

section Bounded

variable {X Y F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [ProperSpace X] [ProperSpace Y] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup F]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  {s : Set X} {t : Set Y}

theorem Continuous.integrableOn_of_isBounded {f : X → F}
    (hf : Continuous f) (hs : Bornology.IsBounded s) : IntegrableOn f s μ :=
  (hf.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

theorem Continuous.integrable_prod_restrict_of_isBounded {f : X × Y → F}
    (hf : Continuous f) (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t) :
    Integrable f ((μ.restrict s).prod (ν.restrict t)) := by
  rw [Measure.prod_restrict]
  exact hf.integrableOn_of_isBounded (hs.prod ht)

end Bounded

namespace MeasureTheory

/-- Integral of the smaller inverse Jacobian of the two endpoint parametrizations. -/
noncomputable def lineMapIntegralFactor (d : ℕ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, (max t (1 - t))⁻¹ ^ d

lemma half_le_max_sub (t : ℝ) : 1 / 2 ≤ max t (1 - t) := by
  rcases le_total (1 / 2) t with h | h
  · exact h.trans (le_max_left ..)
  · exact le_max_of_le_right (by linarith)

lemma continuous_inv_max_sub_pow (d : ℕ) :
    Continuous (fun t : ℝ => (max t (1 - t))⁻¹ ^ d) :=
  ((continuous_id'.max (continuous_const.sub continuous_id')).inv₀
    (fun t => ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_max_sub t)).ne')).pow _

theorem lineMapIntegralFactor_le (d : ℕ) : lineMapIntegralFactor d ≤ 2 ^ d := by
  refine le_trans (b := ∫ _t in Icc (0 : ℝ) 1, (2 : ℝ) ^ d)
    (integral_mono (continuous_inv_max_sub_pow d).integrableOn_Icc (integrable_const _) ?_) ?_
  · intro t
    have ht := half_le_max_sub t
    have hp : 0 < max t (1 - t) := by linarith
    exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) ((inv_le_iff_one_le_mul₀ hp).2 (by linarith)) _
  · simp

theorem lineMapIntegralFactor_eq (d : ℕ) :
    lineMapIntegralFactor d = 2 * ∫ t in (1 / 2 : ℝ)..1, t⁻¹ ^ d := by
  have hc := continuous_inv_max_sub_pow d
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [lineMapIntegralFactor, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable _ 1), two_mul]
  congr 1
  · have he : (∫ t in (0 : ℝ)..1 / 2, (max t (1 - t))⁻¹ ^ d) =
        ∫ t in (0 : ℝ)..1 / 2, (1 - t)⁻¹ ^ d := by
      apply intervalIntegral.integral_congr_Ioo_of_le half
      intro t ht
      simp only [max_eq_right (by linarith [ht.2] : t ≤ 1 - t)]
    rw [he, intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹ ^ d)]
    norm_num
  · apply intervalIntegral.integral_congr_Ioo_of_le h1
    intro t ht
    simp only [max_eq_left (by linarith [ht.1] : 1 - t ≤ t)]

@[simp] theorem lineMapIntegralFactor_zero : lineMapIntegralFactor 0 = 1 := by
  simp [lineMapIntegralFactor]

@[simp] theorem lineMapIntegralFactor_one : lineMapIntegralFactor 1 = 2 * Real.log 2 := by
  simp only [lineMapIntegralFactor_eq, pow_one]
  rw [integral_inv (notMem_uIcc_of_lt (by norm_num) (by norm_num))]
  norm_num

/-- In dimension at least two the factor is explicit. -/
theorem lineMapIntegralFactor_add_two (n : ℕ) :
    lineMapIntegralFactor (n + 2) = 2 * (2 ^ (n + 1) - 1) / (n + 1) := by
  have he : ∀ x : ℝ, x⁻¹ ^ (n + 2) = x ^ (-(↑(n + 2 : ℕ) : ℤ)) := by
    intro x
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [lineMapIntegralFactor_eq]
  simp_rw [he]
  rw [integral_zpow (Or.inr ⟨by omega, notMem_uIcc_of_lt (by norm_num) (by norm_num)⟩),
    show -(↑(n + 2 : ℕ) : ℤ) + 1 = -(↑(n + 1 : ℕ) : ℤ) by omega, one_zpow,
    zpow_neg, zpow_natCast, ← inv_pow, one_div, inv_inv]
  push_cast
  have hn : -((n : ℝ) + 2) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  field_simp [hn]
  ring

theorem one_le_lineMapIntegralFactor (d : ℕ) : 1 ≤ lineMapIntegralFactor d := by
  have he : (∫ _t in Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
  refine he.ge.trans (setIntegral_mono_on (integrable_const _)
    (continuous_inv_max_sub_pow d).integrableOn_Icc measurableSet_Icc ?_)
  intro t ht
  apply one_le_pow₀
  exact (one_le_inv₀ (lt_of_lt_of_le (by norm_num) (half_le_max_sub t))).2
    (max_le ht.2 (sub_le_self _ ht.1))

theorem lineMapIntegralFactor_nonneg (d : ℕ) : 0 ≤ lineMapIntegralFactor d :=
  zero_le_one.trans (one_le_lineMapIntegralFactor d)

theorem half_lineMapIntegralFactor_le (d : ℕ) : lineMapIntegralFactor d / 2 ≤ 2 ^ d :=
  (half_le_self (lineMapIntegralFactor_nonneg d)).trans (lineMapIntegralFactor_le d)

@[simp] theorem lineMapIntegralFactor_two : lineMapIntegralFactor 2 = 2 := by
  norm_num [lineMapIntegralFactor_add_two 0]

@[simp] theorem lineMapIntegralFactor_three : lineMapIntegralFactor 3 = 3 := by
  norm_num [lineMapIntegralFactor_add_two 1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {s : Set E} {f : E → ℝ}

local notation "dim" => Module.finrank ℝ E

/-- Integrate over the image of a contraction toward a star center. -/
theorem Measure.integral_lineMap_le (hs : MeasurableSet s) {x : E} (hx : StarConvex ℝ x s)
    (hi : IntegrableOn f s μ) (h₀ : ∀ y ∈ s, 0 ≤ f y) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ y in s, f (AffineMap.lineMap x y t) ∂μ) ≤ t⁻¹ ^ dim * ∫ y in s, f y ∂μ := by
  simp only [AffineMap.lineMap_apply_module]
  rw [μ.setIntegral_add_smul f ((1 - t) • x) s ht.1, smul_eq_mul, inv_pow]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
    (ae_restrict_of_forall_mem hs h₀) (Eventually.of_forall ?_)) (inv_nonneg.mpr (pow_nonneg ht.1.le _))
  rintro _ ⟨y, hy, rfl⟩
  exact hx hy (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel _ _)

/-- Averaging over both endpoints avoids a singularity at either end of the segment. -/
theorem Measure.integral_integral_lineMap_le (hs : MeasurableSet s) (hb : Bornology.IsBounded s)
    (hc : Convex ℝ s) (hf : Continuous f) (h₀ : ∀ y ∈ s, 0 ≤ f y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x in s, ∫ y in s, f (AffineMap.lineMap x y t) ∂μ ∂μ) ≤
      (max t (1 - t))⁻¹ ^ dim * μ.real s * ∫ z in s, f z ∂μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi (q : ℝ) : Integrable (fun z : E × E => f (AffineMap.lineMap z.1 z.2 q))
      ((μ.restrict s).prod (μ.restrict s)) := by
    apply Continuous.integrable_prod_restrict_of_isBounded _ hb hb
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hbound (q : ℝ) (hq : q ∈ Ioc (0 : ℝ) 1) :
      (∫ x in s, ∫ y in s, f (AffineMap.lineMap x y q) ∂μ ∂μ) ≤
        q⁻¹ ^ dim * μ.real s * ∫ z in s, f z ∂μ := by
    refine le_trans (b := ∫ _ in s, q⁻¹ ^ dim * ∫ z in s, f z ∂μ ∂μ)
      (setIntegral_mono_on (hi q).integral_prod_left (integrable_const _) hs ?_) ?_
    · exact fun x hx => μ.integral_lineMap_le hs (hc.starConvex hx)
        (hf.integrableOn_of_isBounded hb) h₀ hq
    · rw [setIntegral_const, smul_eq_mul, ← mul_assoc, mul_comm (μ.real s)]
  rcases le_total (1 - t) t with h | h
  · rw [max_eq_left h]
    exact hbound t ⟨by linarith, ht.2⟩
  · rw [max_eq_right h, integral_integral_swap (hi t)]
    have hq := hbound (1 - t) ⟨by linarith, sub_le_self _ ht.1⟩
    simpa only [AffineMap.lineMap_apply_module, sub_sub_cancel, add_comm (t • _)] using hq

/-- The integral over chords, averaged in the segment parameter. -/
theorem Measure.integral_prod_lineMap_le (hs : MeasurableSet s) (hb : Bornology.IsBounded s)
    (hc : Convex ℝ s) (hf : Continuous f) (h₀ : ∀ y ∈ s, 0 ≤ f y) :
    (∫ z : E × E, ∫ t in Icc (0 : ℝ) 1, f (AffineMap.lineMap z.1 z.2 t)
      ∂volume ∂(μ.restrict s).prod (μ.restrict s)) ≤
      lineMapIntegralFactor dim * μ.real s * ∫ z in s, f z ∂μ := by
  let ν := μ.restrict s
  let H := fun q : (E × E) × ℝ => f (AffineMap.lineMap q.1.1 q.1.2 q.2)
  have hH : Continuous H := by
    simp only [H, AffineMap.lineMap_apply_module]
    fun_prop
  have hi : Integrable H ((ν.prod ν).prod (volume.restrict (Icc 0 1))) := by
    unfold ν
    rw [Measure.prod_restrict s s]
    exact hH.integrable_prod_restrict_of_isBounded (hb.prod hb) isCompact_Icc.isBounded
  unfold lineMapIntegralFactor
  rw [integral_integral_swap hi, ← integral_mul_const, ← integral_mul_const]
  refine integral_mono_ae hi.integral_prod_right
    (((continuous_inv_max_sub_pow dim).integrableOn_Icc.mul_const _).mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht' : Continuous (fun z : E × E => H (z, t)) :=
    hH.comp (continuous_id.prodMk continuous_const)
  refine Eq.trans_le (integral_prod _ (ht'.integrable_prod_restrict_of_isBounded hb hb))
    (μ.integral_integral_lineMap_le hs hb hc hf h₀ ht)

end MeasureTheory
