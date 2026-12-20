/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
Project credit: https://github.com/optpku/ReasBook
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Almost-everywhere convergence from summable integrals

If the lower integrals of a sequence of nonnegative, almost-everywhere
measurable real functions have finite sum, the pointwise series is
finite almost everywhere. Its terms therefore converge to zero
almost everywhere. For integrable, measurable functions that are nonnegative
almost everywhere, summable Bochner integrals give almost-everywhere summability.

With geometric bounds `(1 / 4) ^ n` on the integrals for `n ≥ 1`,
the module gives pointwise convergence outside a measurable set
whose measure is at most any prescribed positive tolerance.
-/

open Filter
open scoped ENNReal MeasureTheory Topology

public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- A sequence of nonnegative real-valued, almost-everywhere measurable functions converges
to zero almost everywhere if the sum of its lower Lebesgue integrals is finite. -/
theorem ae_tendsto_zero_of_tsum_lintegral_ofReal_ne_top (μ : Measure α)
    (f : ℕ → α → ℝ) (hmeas : ∀ n, AEMeasurable (f n) μ)
    (hnonneg : ∀ n x, 0 ≤ f n x)
    (hsum : (∑' n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) ≠ ⊤) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have hmeas' : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (f n x)) μ :=
    fun n => (hmeas n).ennreal_ofReal
  have hfinite : (∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hmeas']
    exact hsum
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas') hfinite] with x hx
  have hzero : Tendsto (fun n => ENNReal.ofReal (f n x)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_of_lt hx)
  have hreal : (fun n => (ENNReal.ofReal (f n x)).toReal) = fun n => f n x :=
    funext fun n => ENNReal.toReal_ofReal (hnonneg n x)
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero
  change Tendsto (fun n => (ENNReal.ofReal (f n x)).toReal) atTop (𝓝 (0 : ENNReal).toReal) at ht
  rw [hreal, ENNReal.toReal_zero] at ht
  exact ht

/-
The following notice applies to ae_summable_of_summable_integral.
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/

/-- If a sequence of measurable, integrable real functions is termwise nonnegative almost
everywhere and its integrals are summable, then the pointwise series is summable almost
everywhere. -/
theorem ae_summable_of_summable_integral
    {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) μ)
    (hfm : ∀ i, Measurable (f i))
    (hfnonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    (hfsum : Summable (fun n => ∫ ω, f n ω ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun n => f n ω) := by
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (f n ω)
  have hg : ∀ n, AEMeasurable (g n) μ := fun n => (hfm n).aemeasurable.ennreal_ofReal
  have hcoe (n : ℕ) :
      ((∫ ω, f n ω ∂μ).toNNReal : ℝ≥0∞) = ∫⁻ ω, g n ω ∂μ := by
    change ENNReal.ofReal (∫ ω, f n ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ
    rw [integral_eq_lintegral_of_nonneg_ae (hfnonneg n) (hf n).aestronglyMeasurable]
    exact ENNReal.ofReal_toReal (hf n).lintegral_lt_top.ne
  have hfinite : (∫⁻ ω, ∑' n, g n ω ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hg, ← tsum_congr hcoe]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hfsum.toNNReal
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hg) hfinite, ae_all_iff.mpr hfnonneg] with ω hω hnonneg
  refine (ENNReal.summable_toReal hω.ne).congr fun n => ?_
  exact ENNReal.toReal_ofReal (hnonneg n)

/-- If nonnegative real-valued functions are almost-everywhere measurable and their lower
integrals are bounded by `(1/4)^n` for `n ≥ 1`, they converge pointwise to zero outside
a measurable set of measure at most any prescribed positive tolerance. -/
theorem exists_measurableSet_tendsto_zero_of_geometric_lintegral_le (μ : Measure α)
    (f : ℕ → α → ℝ) (hmeas : ∀ n, AEMeasurable (f n) μ)
    (hnonneg : ∀ n x, 0 ≤ f n x)
    (hintegral : ∀ n : ℕ, 1 ≤ n →
      (∫⁻ x, ENNReal.ofReal (f n x) ∂μ) ≤ (1 / 4 : ENNReal) ^ n) :
    ∀ ε : ℝ, 0 < ε →
      ∃ E : Set α, MeasurableSet E ∧ μ E ≤ ENNReal.ofReal ε ∧
        ∀ x ∈ Eᶜ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have hquarter : (1 / 4 : ENNReal) < 1 := by norm_num
  have hgeom : (∑' n : ℕ, (1 / 4 : ENNReal) ^ (n + 1)) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_ne_top (ne_of_lt (hquarter.trans ENNReal.one_lt_top))
      (ENNReal.inv_ne_top.2 (ne_of_gt (tsub_pos_iff_lt.2 hquarter)))
  have hsum : (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (f (n + 1) x) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hgeom
      (ENNReal.tsum_le_tsum fun n => hintegral (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
  have hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) :=
    (ae_tendsto_zero_of_tsum_lintegral_ofReal_ne_top μ (fun n => f (n + 1))
      (fun n => hmeas (n + 1)) (fun n => hnonneg (n + 1)) hsum).mono
        fun _ hx => (tendsto_add_atTop_iff_nat 1).1 hx
  let A := {x | ¬ Tendsto (fun n => f n x) atTop (𝓝 0)}
  have hA : μ A = 0 := ae_iff.mp hae
  intro ε _
  refine ⟨toMeasurable μ A, measurableSet_toMeasurable μ A, ?_, ?_⟩
  · rw [measure_toMeasurable, hA]
    exact zero_le
  · intro x hx
    by_contra h
    exact hx (subset_toMeasurable μ A h)

end MeasureTheory
