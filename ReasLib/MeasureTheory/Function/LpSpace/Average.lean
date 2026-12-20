/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Function.LpConvergence
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Averages in Lᵖ

Taking a constant equal to a function's average is contractive on every finite
measure space. Both averaging and subtracting the average preserve convergence
in Lᵖ, including the essential supremum norm.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {p : ℝ≥0∞}

theorem eLpNorm_const_average_le (hp : 1 ≤ p) (f : X → F) :
    eLpNorm (fun _ => ⨍ x, f x ∂μ) p μ ≤ eLpNorm f p μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  by_cases hf : Integrable f μ
  · have h₀ : μ univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hμ
    have hfin := measure_ne_top μ univ
    have ha : ‖⨍ x, f x ∂μ‖ₑ ≤ (μ univ)⁻¹ * eLpNorm f 1 μ := by
      rw [average_eq, enorm_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
        measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h₀ hfin),
        ENNReal.ofReal_toReal hfin, eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
      exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
    rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' hμ]
    refine (mul_le_mul_left (ha.trans (mul_le_mul_right
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable) _)) _).trans_eq ?_
    rw [mul_assoc, mul_assoc, ← ENNReal.rpow_add _ _ h₀ hfin, sub_add_cancel,
      ENNReal.toReal_one, div_one, ENNReal.rpow_one, mul_left_comm, ENNReal.inv_mul_cancel h₀ hfin,
      mul_one]
  · simp [average_eq, integral_undef hf]

/-- The normalized power mean controls the mean of a vector-valued function.
The bound includes the zero measure and the essential supremum. -/
theorem MemLp.norm_average_le_lpNorm (hf : MemLp f p μ) (hp : 1 ≤ p) :
    ‖⨍ x, f x ∂μ‖ ≤ μ.real univ ^ (-(p.toReal⁻¹)) * lpNorm f p μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [average_eq]
  have h : lpNorm (fun _ => ⨍ x, f x ∂μ) p μ ≤ lpNorm f p μ :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_const_average_le hp _)
  rw [lpNorm_const (zero_lt_one.trans_le hp).ne' hμ] at h
  have hm : 0 < μ.real univ := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ)
    (measure_ne_top _ _)
  rw [Real.rpow_neg hm.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hm _)]
  exact h

omit [NormedSpace ℝ F] in
theorem MemLp.average_norm_le_lpNorm (hf : MemLp f p μ) (hp : 1 ≤ p) :
    ⨍ x, ‖f x‖ ∂μ ≤ μ.real univ ^ (-(p.toReal⁻¹)) * lpNorm f p μ := by
  have h := hf.norm.norm_average_le_lpNorm hp
  rw [Real.norm_eq_abs, lpNorm_norm hf.aestronglyMeasurable] at h
  exact (le_abs_self _).trans h

variable [Fact (1 ≤ p)] {u : ℕ → X → F}

theorem TendstoInLp.const_average (h : TendstoInLp p μ u f) :
    TendstoInLp p μ (fun n _ => ⨍ x, u n x ∂μ) (fun _ => ⨍ x, f x ∂μ) := by
  have hp : 1 ≤ p := Fact.out
  refine tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun _ => memLp_const _, memLp_const _,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tendsto_eLpNorm
      (fun _ => zero_le) fun n => ?_⟩
  simpa only [average_sub ((h.memLpSeq n).integrable hp) (h.memLp.integrable hp)]
    using! eLpNorm_const_average_le (μ := μ) hp (u n - f)

theorem TendstoInLp.sub_average (h : TendstoInLp p μ u f) :
    TendstoInLp p μ (fun n x => u n x - ⨍ y, u n y ∂μ) (fun x => f x - ⨍ y, f y ∂μ) :=
  h.sub h.const_average

section

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)]

omit [IsFiniteMeasure μ] in
lemma eval_average_piLp {r : ℝ≥0∞} [Fact (1 ≤ r)] {u : X → PiLp r V}
    (hu : Integrable u μ) (i : ι) :
    (⨍ x, u x ∂μ) i = ⨍ x, u x i ∂μ := by
  rw [average_eq, average_eq, PiLp.smul_apply, eval_integral_piLp (fun j => hu.eval_piLp j)]

theorem MemLp.integral_norm_sub_average_sq_piLp {u : X → PiLp 2 V} (hu : MemLp u 2 μ) :
    (∫ x, ‖u x - ⨍ y, u y ∂μ‖ ^ 2 ∂μ) =
      ∑ i, ∫ x, ‖u x i - ⨍ y, u y i ∂μ‖ ^ 2 ∂μ := by
  simp_rw [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply,
    eval_average_piLp (hu.integrable (by norm_num))]
  exact integral_finsetSum _ fun i _ => ((hu.eval_piLp i).sub (memLp_const _)).norm.integrable_sq

theorem MemLp.integral_norm_sub_average_sq_euclidean {u : X → EuclideanSpace ℝ ι}
    (hu : MemLp u 2 μ) :
    (∫ x, ‖u x - ⨍ y, u y ∂μ‖ ^ 2 ∂μ) =
      ∑ i, ∫ x, (u x i - ⨍ y, u y i ∂μ) ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using hu.integral_norm_sub_average_sq_piLp

end

end MeasureTheory
