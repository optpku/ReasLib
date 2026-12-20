/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.Egorov

/-!
# Egorov’s theorem for real-valued functions

On a finite measure space, a sequence of measurable real-valued functions
converging almost everywhere to a measurable function converges uniformly
on a measurable set whose complement has measure strictly below any
prescribed positive tolerance.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- If a sequence of measurable real-valued functions on a finite measure space converges
almost everywhere to a measurable function, then for every positive `ε` it converges uniformly
on a measurable set whose complement has measure strictly less than `ε`. -/
theorem exists_measurableSet_tendstoUniformlyOn_of_ae_tendsto
    {fSeq : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hf : ∀ n, Measurable (fSeq n)) (hg : Measurable f)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set Ω, MeasurableSet A ∧
      μ Aᶜ < ENNReal.ofReal ε ∧ TendstoUniformlyOn fSeq f atTop A := by
  -- Convert measurability to strong measurability and apply Egorov at half the tolerance.
  obtain ⟨t, ht_meas, ht_small, ht_uniform⟩ :=
    tendstoUniformlyOn_of_ae_tendsto'
      (fun n ↦ (hf n).stronglyMeasurable) hg.stronglyMeasurable h_tendsto
      (ε := ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨tᶜ, ht_meas.compl, ?_, ht_uniform⟩
  simpa only [compl_compl] using
    (lt_of_le_of_lt ht_small ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self_iff.mpr hε)))

end MeasureTheory
