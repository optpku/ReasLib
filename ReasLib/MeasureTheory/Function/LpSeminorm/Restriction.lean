/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Restricting Lᵖ seminorms to an essential support -/

public section

open scoped ENNReal
open Set Filter

namespace MeasureTheory

variable {X F : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [NormedAddCommGroup F] {p : ℝ≥0∞} {f : X → F} {s t : Set X}

/-- A uniform integral comparison gives a quantitative bound for the pushforward. -/
theorem Measure.map_le_smul_of_lintegral_comp_le {Y : Type*} [MeasurableSpace Y]
    {φ : X → Y} {ρ : Measure Y} {c : ℝ≥0∞} (hφ : Measurable φ)
    (h : ∀ g : Y → ℝ≥0∞, Measurable g → (∫⁻ x, g (φ x) ∂μ) ≤ c * ∫⁻ y, g y ∂ρ) :
    μ.map φ ≤ c • ρ := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hm : Measurable (s.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hs
  have hb := h _ hm
  rw [← lintegral_map hm hφ, lintegral_indicator hs, lintegral_indicator hs] at hb
  simpa [Measure.smul_apply] using hb

theorem lintegral_eq_restrict_of_zero_off {g : X → ℝ≥0∞} (hs : MeasurableSet s)
    (hz : ∀ x ∉ s, g x = 0) :
    (∫⁻ x, g x ∂μ) = ∫⁻ x in s, g x ∂μ := by
  rw [← lintegral_indicator hs, Set.indicator_eq_self.mpr (Function.support_subset_iff'.mpr hz)]

/-- Restricting to a measurable set outside of which a function vanishes a.e.
does not change its seminorm. No measurability of the function is required. -/
theorem eLpNorm_eq_restrict_of_ae_zero_off (hs : NullMeasurableSet s μ)
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    eLpNorm f p μ = eLpNorm f p (μ.restrict s) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hf] with x hx
  by_cases h : x ∈ s
  · exact (indicator_of_mem h _).symm
  · rw [indicator_of_notMem h, hx h]

theorem ae_restrict_sdiff_iff {P : X → Prop} (ht : MeasurableSet t) :
    (∀ᵐ x ∂μ.restrict (s \ t), P x) ↔ ∀ᵐ x ∂μ.restrict s, x ∉ t → P x := by
  rw [Set.sdiff_eq, Set.inter_comm, ← Measure.restrict_restrict ht.compl,
    ae_restrict_iff' ht.compl]
  rfl

/-- Cutting a function down to an essential support does not change its
almost-everywhere class on the ambient set. -/
theorem indicator_ae_eq_of_ae_zero_on_sdiff {Y : Type*} [Zero Y] {g : X → Y}
    (ht : MeasurableSet t) (hg : g =ᵐ[μ.restrict (s \ t)] 0) :
    t.indicator g =ᵐ[μ.restrict s] g := by
  apply indicator_ae_eq_of_restrict_compl_ae_eq_zero ht
  rwa [Measure.restrict_restrict ht.compl, inter_comm, ← sdiff_eq]

@[deprecated_arg hs _hs (since := "2026-12-15")]
theorem eLpNorm_restrict_eq_of_ae_zero_on_diff
    (_hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s)
    (hf : ∀ᵐ x ∂μ.restrict (s \ t), f x = 0) :
    eLpNorm f p (μ.restrict s) = eLpNorm f p (μ.restrict t) := by
  have h := (ae_restrict_sdiff_iff ht).mp hf
  rw [eLpNorm_eq_restrict_of_ae_zero_off ht.nullMeasurableSet h,
    Measure.restrict_restrict_of_subset hts]

theorem eLpNorm_le_of_restrict_le_smul {c : ℝ≥0∞}
    (hs : NullMeasurableSet s ν) (hz : ∀ᵐ x ∂ν, x ∉ s → f x = 0)
    (h : ν.restrict s ≤ c • μ) :
    eLpNorm f p ν ≤ c ^ (1 / p).toReal * eLpNorm f p μ := by
  rw [eLpNorm_eq_restrict_of_ae_zero_off hs hz]
  exact eLpNorm_le_of_measure_le_smul h

/-- To transfer an Lᵖ bound, measure domination is only needed on the
essential support of the function. -/
theorem MemLp.of_restrict_le_smul {c : ℝ≥0∞} (hf : MemLp f p μ)
    (hs : NullMeasurableSet s ν) (hz : ∀ᵐ x ∂ν, x ∉ s → f x = 0)
    (hc : c ≠ ∞) (h : ν.restrict s ≤ c • μ) : MemLp f p ν := by
  rw [memLp_iff, eLpNorm_eq_restrict_of_ae_zero_off hs hz]
  exact (hf.of_measure_le_smul hc h).eLpNorm_lt_top

/-- Extend membership from the restriction to an essential support. -/
theorem MemLp.of_restrict_of_ae_zero_off (hf : MemLp f p (μ.restrict s))
    (hs : NullMeasurableSet s μ) (hz : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    MemLp f p μ :=
  hf.of_restrict_le_smul hs hz ENNReal.one_ne_top (by rw [one_smul])

end MeasureTheory
