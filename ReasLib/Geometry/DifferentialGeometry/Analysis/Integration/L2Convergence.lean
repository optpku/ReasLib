/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.MeasureTheory.Function.L2Space
import ReasLib.MeasureTheory.Function.LpConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Integration

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}


theorem tendsto_eLpNorm_one_of_two [IsFiniteMeasure μ] {f : ℕ → α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hlim : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 1 μ) atTop (𝓝 0) := by
  let C : ℝ≥0∞ := μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (measure_ne_top μ Set.univ)
  have hlim' : Tendsto (fun n => eLpNorm (f n) 2 μ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hC)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ => bot_le) (fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hf n))

theorem tendsto_integral_mul_of_eLpNorm_two {f : ℕ → α → ℝ} {u v : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * v x ∂μ) atTop (𝓝 (∫ x, u x * v x ∂μ)) := by
  have h : TendstoInLp 2 μ f u := tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨hf, hu, hlim⟩
  exact h.integral_mul (TendstoInLp.const hv)

theorem tendsto_integral_sq_of_eLpNorm_two {f : ℕ → α → ℝ} {u : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 (∫ x, u x ^ 2 ∂μ)) := by
  exact TendstoInLp.integral_sq (u := f) (a := u)
    (tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨hf, hu, hlim⟩)

theorem tendsto_integral_mul_of_eLpNorm_two_two
    {f g : ℕ → α → ℝ} {u v : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hflim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 μ) atTop (𝓝 0))
    (hglim : Tendsto (fun n => eLpNorm (fun x => g n x - v x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, u x * v x ∂μ)) := by
  have h : TendstoInLp 2 μ f u := tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨hf, hu, hflim⟩
  have k : TendstoInLp 2 μ g v := tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨hg, hv, hglim⟩
  exact h.integral_mul k

theorem exists_eLpNorm_bound_of_tendsto_two {f : ℕ → α → ℝ} {u : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 μ) atTop (𝓝 0)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, eLpNorm (f n) 2 μ ≤ C := by
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u hu).2 hlim
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hLp).exists_norm_le
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun n => ?_⟩
  calc
    eLpNorm (f n) 2 μ = ENNReal.ofReal ‖(hf n).toLp (f n)‖ := by
      rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hf n).eLpNorm_ne_top]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC _ ⟨n, rfl⟩)


theorem tendsto_integral_weighted_sq_of_eLpNorm_two
    {f : ℕ → α → ℝ} {u R : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ) (hR : MemLp R ⊤ μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, R x * f n x ^ 2 ∂μ) atTop
      (𝓝 (∫ x, R x * u x ^ 2 ∂μ)) := by
  have h : TendstoInLp 2 μ f u := tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨hf, hu, hlim⟩
  simpa only [sq] using (TendstoInLp.const hR).integral_mul (h.mul (r := 1) h)

end DifferentialGeometry.Analysis.Integration
