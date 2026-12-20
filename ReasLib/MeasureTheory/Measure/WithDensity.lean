/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Measures defined by densities

Two measurable densities with respect to the same base measure agree almost
everywhere if they define the same σ-finite measure. Under a measure-preserving
measurable equivalence the density is composed with the inverse map.
The first marginal of a weighted product of s-finite measures has density
obtained by integrating out the second coordinate.

`Measure.withRealDensity` uses `ENNReal.ofReal` to turn a real weight into
a nonnegative density. Pointwise lower and upper bounds on the weight
give comparisons with the base measure on null-measurable sets.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 2, 5, 6, 7, and 8.
-/

public section

open scoped MeasureTheory ENNReal

namespace MeasureTheory.MeasurePreserving

/-- Pulling back the density preserves the change of variables, including on restricted
measures. No measurability assumption is required on the density. -/
theorem withDensity_comp_emb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α → β} (he : MeasurePreserving e μ ν)
    (hem : MeasurableEmbedding e) (w : β → ℝ≥0∞) :
    MeasurePreserving e (μ.withDensity (w ∘ e)) (ν.withDensity w) := by
  refine ⟨he.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs]
  exact he.setLIntegral_comp_preimage_emb hem w s

/-- A measure-preserving equivalence transports densities by composition with its inverse. -/
theorem map_withDensity_equiv' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν)
    (g : α → ℝ≥0∞) :
    Measure.map e (μ.withDensity g) = ν.withDensity (fun y ↦ g (e.symm y)) := by
  simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using
    (he.withDensity_comp_emb e.measurableEmbedding (fun y ↦ g (e.symm y))).map_eq

end MeasureTheory.MeasurePreserving

namespace MeasureTheory.Measure

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- If two measurable densities with respect to a measure `μ` define the same σ-finite
measure `ν`, then they agree `μ`-almost everywhere. -/
theorem ae_eq_of_withDensity_eq {μ ν : Measure Ω} [SigmaFinite ν]
    {f₁ f₂ : Ω → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h₁ : μ.withDensity f₁ = ν) (h₂ : μ.withDensity f₂ = ν) :
    f₁ =ᵐ[μ] f₂ := by
  have h_spanning :
      ∀ n, ∀ᵐ x ∂μ, x ∈ spanningSets ν n → f₁ x = f₂ x := by
    intro n
    let s := spanningSets ν n
    have hs : MeasurableSet s := measurableSet_spanningSets ν n
    have hνs : ν s < ∞ := measure_spanningSets_lt_top ν n
    have h_restrict :
        (μ.restrict s).withDensity f₁ = (μ.restrict s).withDensity f₂ := by
      rw [← restrict_withDensity hs, h₁, ← h₂, restrict_withDensity hs]
    have hf₁_lt_top : ∫⁻ x, f₁ x ∂μ.restrict s ≠ ∞ := by
      rw [← withDensity_apply _ hs, h₁]
      exact hνs.ne
    exact (ae_restrict_iff' hs).mp <|
      (withDensity_eq_iff hf₁.aemeasurable.restrict hf₂.aemeasurable.restrict hf₁_lt_top).mp
        h_restrict
  filter_upwards [ae_all_iff.2 h_spanning] with x hx
  exact hx (spanningSetsIndex ν x) (mem_spanningSetsIndex ν x)

section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The first projection of a product of s-finite measures weighted by a measurable density
has density given by integrating out the second coordinate. -/
theorem map_fst_prod_withDensity (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ((μ.prod ν).withDensity (Function.uncurry f)).map Prod.fst =
      μ.withDensity (fun x ↦ ∫⁻ y, f x y ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by
    ext z
    simp
  rw [hpre, setLIntegral_prod _ hf.aemeasurable.restrict]
  simp [Measure.restrict_univ, Function.uncurry]

end

/-- A volume-preserving measurable equivalence transports a
`withDensity` measure by precomposing the density with the inverse equivalence. -/
@[deprecated_arg hg _hg (since := "2026-12-15")]
lemma map_withDensity_of_volumePreserving {α β : Type*}
    [MeasureSpace α] [MeasureSpace β]
    (e : α ≃ᵐ β) (hpres : MeasurePreserving e volume volume)
    (g : α → ENNReal) (_hg : Measurable g) :
    Measure.map e (volume.withDensity g) =
      volume.withDensity (fun y : β ↦ g (e.symm y)) := by
  exact hpres.map_withDensity_equiv' g

/-- The measure with density `ENNReal.ofReal ∘ H` with respect to `μ`, for a real weight `H`. -/
@[expose] noncomputable def withRealDensity (μ : Measure Ω) (H : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun ω ↦ ENNReal.ofReal (H ω))

/-- Replacing `H` by the measurable representative supplied by
integrability does not change `withRealDensity μ H`. -/
theorem withRealDensity_eq_aeStronglyMeasurable_mk
    (μ : Measure Ω) {H : Ω → ℝ} (hH_int : Integrable H μ) :
    withRealDensity μ H =
      withRealDensity μ (hH_int.aestronglyMeasurable.mk H) := by
  -- `withDensity` depends on the density only up to `μ`-almost-everywhere equality.
  simp only [withRealDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [hH_int.aestronglyMeasurable.ae_eq_mk] with ω hω
  simp [hω]

/-- Compare measures directly from an almost everywhere upper bound on the weight. -/
theorem withRealDensity_le_smul {μ : Measure Ω} {w : Ω → ℝ} {C : ℝ}
    (h : ∀ᵐ x ∂μ, w x ≤ C) : μ.withRealDensity w ≤ ENNReal.ofReal C • μ := by
  rw [← withDensity_const]
  exact withDensity_mono (h.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)

/-- The reverse comparison follows from an almost everywhere reciprocal bound. -/
theorem le_smul_withRealDensity {μ : Measure Ω} {w : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᵐ x ∂μ, 1 ≤ C * w x) : μ ≤ ENNReal.ofReal C • μ.withRealDensity w := by
  rw [withRealDensity, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine (withDensity_one (μ := μ)).symm.le.trans (withDensity_mono ?_)
  filter_upwards [h] with x hx
  change 1 ≤ ENNReal.ofReal C * ENNReal.ofReal (w x)
  rw [← ENNReal.ofReal_mul hC]
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hx

/-- On a null-measurable set where the density is bounded below by
`(N + 1)⁻¹`, the ambient measure is controlled by the weighted measure. -/
theorem le_nat_mul_withRealDensity_of_lowerBound
    (μ : Measure Ω) {Hm : Ω → ℝ} {s : Set Ω}
    (hs : NullMeasurableSet s μ) (N : ℕ)
    (h_lower : ∀ ω ∈ s, (1 : ℝ) / (N + 1) ≤ Hm ω) :
    μ s ≤ (N + 1 : ℝ≥0∞) * withRealDensity μ Hm s := by
  have h := le_smul_withRealDensity (μ := μ.restrict s) (w := Hm)
    (C := N + 1) (by positivity) ((ae_restrict_iff'₀ hs).mpr
      (Filter.Eventually.of_forall fun x hx ↦ by
        rw [mul_comm]
        exact (div_le_iff₀ (by positivity : 0 < (N : ℝ) + 1)).mp (h_lower x hx)))
  rw [withRealDensity, withDensity_apply₀ _ hs]
  simpa [withRealDensity, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    ENNReal.ofReal_add] using h Set.univ

/-- On a null-measurable set where the density is bounded above by
`N + 1`, the weighted measure is controlled by the ambient measure. -/
theorem withRealDensity_le_nat_mul_of_upperBound
    (μ : Measure Ω) {Hm : Ω → ℝ} {s : Set Ω}
    (hs : NullMeasurableSet s μ) (N : ℕ)
    (h_upper : ∀ ω ∈ s, Hm ω < N + 1) :
    withRealDensity μ Hm s ≤ (N + 1 : ℝ≥0∞) * μ s := by
  have h := withRealDensity_le_smul (μ := μ.restrict s) (w := Hm) (C := N + 1)
    ((ae_restrict_iff'₀ hs).mpr (Filter.Eventually.of_forall fun x hx ↦ (h_upper x hx).le))
  rw [withRealDensity, withDensity_apply₀ _ hs]
  simpa [withRealDensity, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    ENNReal.ofReal_add] using h Set.univ

end MeasureTheory.Measure

namespace MeasureTheory.MeasurePreserving

/-- A measure-preserving measurable equivalence transports a measure weighted by a measurable
density to the target measure weighted by that density composed with the inverse equivalence. -/
@[deprecated_arg hg _hg (since := "2026-12-15")]
theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (hpres : MeasurePreserving e μ ν)
    (g : α → ℝ≥0∞) (_hg : Measurable g) :
    Measure.map e (μ.withDensity g) = ν.withDensity (fun y ↦ g (e.symm y)) := by
  exact hpres.map_withDensity_equiv' g

end MeasureTheory.MeasurePreserving
