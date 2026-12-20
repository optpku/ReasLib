/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Function.LpSeminorm.Power
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Integral power means and estimates for nested averages

A weighted power mean bounds the power of a Bochner average. For nested
sets this controls the distance between the averages by the oscillation
on the larger set.
-/

public section

namespace MeasureTheory

open scoped ENNReal
open Function Filter

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {p : ℝ}

/-- Weighted power mean for nonnegative functions in real integral notation. -/
theorem integral_mul_rpow_le {f w : X → ℝ} (hp : 1 ≤ p) (hf : ∀ x, 0 ≤ f x)
    (hw : ∀ x, 0 ≤ w x) (hm : AEMeasurable f μ) (hwi : Integrable w μ)
    (hi : Integrable (fun x => f x ^ p * w x) μ) :
    (∫ x, f x * w x ∂μ) ^ p ≤
      (∫ x, w x ∂μ) ^ (p - 1) * ∫ x, f x ^ p * w x ∂μ := by
  have hp₀ := zero_le_one.trans hp
  have h₀ : 0 ≤ (fun x => f x * w x) := fun x => mul_nonneg (hf x) (hw x)
  have h₁ : 0 ≤ (fun x => f x ^ p * w x) := fun x => mul_nonneg (Real.rpow_nonneg (hf x) p) (hw x)
  have hw₀ : 0 ≤ ∫ x, w x ∂μ := integral_nonneg fun x => hw x
  have h := enorm_integral_le_lintegral_enorm (μ := μ) (fun x => f x * w x)
  simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg h₀), abs_of_nonneg (h₀ _),
    ENNReal.ofReal_mul (hf _)] at h
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hw₀ _)
    (integral_nonneg h₁))).mp
  rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg h₀) hp₀,
    ENNReal.ofReal_mul (Real.rpow_nonneg hw₀ _),
    ← ENNReal.ofReal_rpow_of_nonneg hw₀ (sub_nonneg.mpr hp),
    ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall hw),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h₁)]
  simp only [ENNReal.ofReal_mul (Real.rpow_nonneg (hf _) p),
    ← ENNReal.ofReal_rpow_of_nonneg (hf _) hp₀]
  exact (ENNReal.rpow_le_rpow h hp₀).trans
    (lintegral_mul_rpow_le hp hm.ennreal_ofReal hwi.aemeasurable.ennreal_ofReal)

section Mean

variable [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

/-- Power mean for the norm of a Bochner integral. -/
theorem norm_integral_rpow_le (hp : 1 ≤ p) (hm : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => ‖f x‖ ^ p) μ) :
    ‖∫ x, f x ∂μ‖ ^ p ≤ μ.real Set.univ ^ (p - 1) * ∫ x, ‖f x‖ ^ p ∂μ := by
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _)
    (zero_le_one.trans hp)).trans ?_
  simpa only [mul_one, integral_const, smul_eq_mul] using
    integral_mul_rpow_le hp (fun x => norm_nonneg (f x)) (fun _ => zero_le_one)
      hm.norm.aemeasurable (integrable_const (1 : ℝ)) (by simpa only [mul_one] using hi)

/-- Jensen's inequality for the power of the norm, including zero measure. -/
theorem norm_average_rpow_le (hp : 1 ≤ p) (hm : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => ‖f x‖ ^ p) μ) :
    ‖⨍ x, f x ∂μ‖ ^ p ≤ ⨍ x, ‖f x‖ ^ p ∂μ := by
  by_cases h : μ = 0
  · simp [h, average_eq, Real.zero_rpow (show p ≠ 0 from (zero_lt_one.trans_le hp).ne')]
  have : NeZero μ := ⟨h⟩
  have hμ : 0 < μ.real Set.univ := measureReal_univ_pos
  rw [average_eq, norm_smul, Real.norm_of_nonneg (by positivity), average_eq, smul_eq_mul,
    Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow hμ.le]
  refine (mul_le_mul_of_nonneg_left (norm_integral_rpow_le hp hm hi) (by positivity)).trans_eq ?_
  rw [← mul_assoc, Real.rpow_sub hμ, Real.rpow_one, ← mul_div_assoc,
    inv_mul_cancel₀ (by positivity), one_div]

end Mean

section Oscillation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : X → E} {s t : Set X}

theorem IntegrableOn.norm_sub_setAverage_rpow_le (hf : IntegrableOn f s μ)
    (hs : 0 < μ.real s) (a : E) (hp : 1 ≤ p)
    (hi : IntegrableOn (fun x => ‖a - f x‖ ^ p) s μ) :
    ‖a - ⨍ x in s, f x ∂μ‖ ^ p ≤ (μ.real s)⁻¹ * ∫ x in s, ‖a - f x‖ ^ p ∂μ := by
  obtain ⟨h₀, hfin⟩ := ENNReal.toReal_pos_iff.mp hs
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hfin.ne
  have h := norm_average_rpow_le hp
    ((integrable_const a).sub hf.integrable).aestronglyMeasurable hi
  rw [setAverage_sub (integrableOn_const hfin.ne) hf, setAverage_const h₀.ne' hfin.ne] at h
  rw [← smul_eq_mul, ← setAverage_eq]
  exact h

theorem IntegrableOn.norm_sub_setAverage_le (hf : IntegrableOn f s μ)
    (hs₀ : μ s ≠ 0) (hs : μ s ≠ ∞) (a : E) :
    ‖a - ⨍ y in s, f y ∂μ‖ ≤ (μ.real s)⁻¹ * ∫ y in s, ‖a - f y‖ ∂μ := by
  have hi : IntegrableOn (fun x => ‖a - f x‖) s μ :=
    ((integrableOn_const hs).sub hf).norm
  simpa only [Real.rpow_one] using hf.norm_sub_setAverage_rpow_le
    (ENNReal.toReal_pos hs₀ hs) a le_rfl (by simpa only [Real.rpow_one] using hi)

/-- The mean oscillation is bounded by some pairwise oscillation, even for
Banach-valued functions where the mean need not belong to the image. -/
theorem IntegrableOn.exists_norm_sub_ge_meanOscillation (hf : IntegrableOn f s μ)
    (hs₀ : μ s ≠ 0) (hs : μ s ≠ ∞) :
    ∃ x ∈ s, ∃ y ∈ s, (⨍ z in s, ‖f z - ⨍ w in s, f w ∂μ‖ ∂μ) ≤ ‖f x - f y‖ := by
  have hi : IntegrableOn (fun z => ‖f z - ⨍ w in s, f w ∂μ‖) s μ :=
    (hf.sub (integrableOn_const hs)).norm
  obtain ⟨x, hx, h⟩ := exists_setAverage_le hs₀ hs hi
  have hj : IntegrableOn (fun y => ‖f x - f y‖) s μ :=
    ((integrableOn_const hs).sub hf).norm
  obtain ⟨y, hy, k⟩ := exists_setAverage_le hs₀ hs hj
  rw [setAverage_eq, smul_eq_mul] at k
  exact ⟨x, hx, y, hy, h.trans ((hf.norm_sub_setAverage_le hs₀ hs _).trans k)⟩

/-- Averages over an arbitrary subdomain against an external reference value. -/
theorem IntegrableOn.norm_setAverage_sub_const_rpow_le (hf : IntegrableOn f t μ)
    (hst : s ⊆ t) (hs : 0 < μ.real s) (a : E) (hp : 1 ≤ p)
    (hi : IntegrableOn (fun x => ‖f x - a‖ ^ p) t μ) :
    ‖(⨍ x in s, f x ∂μ) - a‖ ^ p ≤
      (μ.real s)⁻¹ * ∫ x in t, ‖f x - a‖ ^ p ∂μ := by
  have hi' : IntegrableOn (fun x => ‖a - f x‖ ^ p) t μ := by
    simpa only [norm_sub_rev a] using hi
  have h := (hf.mono_set hst).norm_sub_setAverage_rpow_le hs a hp (hi'.mono_set hst)
  simpa only [norm_sub_rev a] using h.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi' (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
      hst.eventuallyLE) (inv_nonneg.mpr hs.le))

theorem IntegrableOn.norm_setAverage_sub_const_le (hf : IntegrableOn f t μ)
    (hst : s ⊆ t) (hs : 0 < μ.real s) (ht : μ t ≠ ∞) (a : E) :
    ‖(⨍ x in s, f x ∂μ) - a‖ ≤
      (μ.real s)⁻¹ * ∫ x in t, ‖f x - a‖ ∂μ := by
  have hi : IntegrableOn (fun x => ‖f x - a‖) t μ :=
    (hf.sub (integrableOn_const ht)).norm
  simpa only [Real.rpow_one] using hf.norm_setAverage_sub_const_rpow_le hst hs a
    le_rfl (by simpa only [Real.rpow_one] using hi)

/-- The cost of replacing the averaging set by a larger one is its mass ratio. -/
theorem IntegrableOn.norm_setAverage_sub_const_le_mul (hf : IntegrableOn f t μ)
    (hst : s ⊆ t) (hs : 0 < μ.real s) (ht : 0 < μ.real t) (a : E)
    {K : ℝ} (hK : μ.real t ≤ K * μ.real s) :
    ‖(⨍ x in s, f x ∂μ) - a‖ ≤ K * ⨍ x in t, ‖f x - a‖ ∂μ := by
  rw [setAverage_eq (f := fun x => ‖f x - a‖), smul_eq_mul, ← mul_assoc]
  refine (hf.norm_setAverage_sub_const_le hst hs (ENNReal.toReal_pos_iff.mp ht).2.ne a).trans ?_
  exact mul_le_mul_of_nonneg_right (by rw [← div_eq_mul_inv, le_div_iff₀ ht,
    mul_comm, ← div_eq_mul_inv, div_le_iff₀ hs]; exact hK)
    (integral_nonneg fun _ => norm_nonneg _)

/-- Oscillation of two means on nested domains, with no condition on the boundary. -/
theorem IntegrableOn.norm_setAverage_sub_setAverage_rpow_le (hf : IntegrableOn f t μ)
    (hst : s ⊆ t) (hs : 0 < μ.real s) (hp : 1 ≤ p)
    (hi : IntegrableOn (fun x => ‖f x - ⨍ y in t, f y ∂μ‖ ^ p) t μ) :
    ‖(⨍ x in s, f x ∂μ) - (⨍ x in t, f x ∂μ)‖ ^ p ≤
      (μ.real s)⁻¹ * ∫ x in t, ‖f x - ⨍ y in t, f y ∂μ‖ ^ p ∂μ := by
  exact hf.norm_setAverage_sub_const_rpow_le hst hs _ hp hi

theorem IntegrableOn.norm_setAverage_sub_setAverage_le (hf : IntegrableOn f t μ)
    (hst : s ⊆ t) (hs : 0 < μ.real s) (ht : μ t ≠ ∞) :
    ‖(⨍ x in s, f x ∂μ) - (⨍ x in t, f x ∂μ)‖ ≤
      (μ.real s)⁻¹ * ∫ x in t, ‖f x - ⨍ y in t, f y ∂μ‖ ∂μ := by
  exact hf.norm_setAverage_sub_const_le hst hs ht _

theorem MemLp.norm_setAverage_sub_const_sq_le (hf : MemLp f 2 (μ.restrict s))
    (hs : 0 < μ.real s) (a : E) :
    ‖(⨍ x in s, f x ∂μ) - a‖ ^ 2 ≤
      (μ.real s)⁻¹ * ∫ x in s, ‖f x - a‖ ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.restrict s) :=
    isFiniteMeasure_restrict.mpr (ENNReal.toReal_pos_iff.mp hs).2.ne
  have hi : IntegrableOn f s μ := hf.integrable (by norm_num)
  have h := hi.norm_sub_setAverage_rpow_le hs a (by norm_num : (1 : ℝ) ≤ 2)
    (by simpa [IntegrableOn] using ((memLp_const a).sub hf).integrable_norm_rpow')
  simpa only [Real.rpow_two, norm_sub_rev a] using h

theorem MemLp.norm_setAverage_sub_setAverage_sq_le (hf : MemLp f 2 (μ.restrict t))
    (hst : s ⊆ t) (hs : 0 < μ.real s) (ht : μ t ≠ ∞) :
    ‖(⨍ x in s, f x ∂μ) - (⨍ x in t, f x ∂μ)‖ ^ 2 ≤
      (μ.real s)⁻¹ * ∫ x in t, ‖f x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.restrict t) := isFiniteMeasure_restrict.mpr ht
  have hi : IntegrableOn f t μ := hf.integrable (by norm_num)
  have h := hi.norm_setAverage_sub_setAverage_rpow_le hst hs (by norm_num : (1 : ℝ) ≤ 2)
    (by simpa [IntegrableOn] using (hf.sub (memLp_const (⨍ y in t, f y ∂μ))).integrable_norm_rpow')
  simpa only [Real.rpow_two] using h

end Oscillation

end MeasureTheory
