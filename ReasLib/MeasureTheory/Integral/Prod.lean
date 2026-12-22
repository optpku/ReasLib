/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product integrals, skew products and Fubini on the real plane

For a measurable nonnegative integrand, a pushforward on the right factor of a
product measure can be replaced by composition with the map in the second
coordinate, assuming the right measure is s-finite.

For an almost-everywhere measurable, absolutely integrable function on the real
plane, the coordinate sections are integrable almost everywhere and the two
iterated integrals equal the product integral. The same equalities hold for the
absolute value.

## References

* Terence Tao, *Analysis II*, Section 8.5.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

section SkewProduct

variable {Z W Y F : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Y]
  {μ : Measure Z} {ν : Measure W} [SFinite μ] [SFinite ν]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fubini along a map carrying a product measure to the target measure. -/
lemma MeasurePreserving.fubini {ρ : Measure Y} {T : W × Z → Y} {f : Y → F}
    (m : MeasurePreserving T (ν.prod μ) ρ) (h : Integrable f ρ) :
    Integrable (f ∘ T) (ν.prod μ) ∧
      ∫ k, ∫ g, f (T (k, g)) ∂μ ∂ν = ∫ y, f y ∂ρ := by
  have hi := (m.integrable_comp h.1).mpr h
  refine ⟨hi, (integral_prod _ hi).symm.trans ?_⟩
  rw [← m.map_eq, integral_map m.measurable.aemeasurable (by rw [m.map_eq]; exact h.1)]
  rfl

/-- A family of measure-preserving maps on the second factor can be applied
under the integral before reversing the order of integration. -/
theorem integral_comp_skewProduct {T : W → Z → Z}
    (ht : Measurable (Function.uncurry T)) (h : ∀ᵐ k ∂ν, μ.map (T k) = μ)
    {f : W × Z → F} (hf : Integrable f (ν.prod μ)) :
    Integrable (fun g => ∫ k, f (k, T k g) ∂ν) μ ∧
      (∫ g, ∫ k, f (k, T k g) ∂ν ∂μ) = ∫ k, ∫ g, f (k, g) ∂μ ∂ν := by
  have hm := ((MeasurePreserving.id ν).skew_product ht h).comp μ.measurePreserving_swap
  obtain ⟨hi, he⟩ := hm.fubini hf
  exact ⟨hi.integral_prod_left, he.trans (integral_prod _ hf)⟩

/-- Averaging an integrable function over a probability family of symmetries
preserves its integral. No action law on the parameters is required. -/
theorem Integrable.integral_eq_of_average [CompleteSpace F] [IsProbabilityMeasure ν] {T : W → Z → Z}
    {f g : Z → F} (hf : Integrable f μ) (ht : Measurable (Function.uncurry T))
    (h : ∀ᵐ k ∂ν, μ.map (T k) = μ)
    (hg : ∀ᵐ z ∂μ, ∫ k, f (T k z) ∂ν = g z) :
    ∫ z, f z ∂μ = ∫ z, g z ∂μ := by
  refine Eq.trans ?_ (integral_congr_ae hg)
  simpa [integral_const, Measure.real] using (integral_comp_skewProduct ht h (hf.comp_snd ν)).2.symm

/-- A nonnegative function dominated by an average over measure-preserving
transformations has at most the integral of the original function. -/
theorem Integrable.integral_le_of_le_average [IsProbabilityMeasure ν] {T : W → Z → Z}
    {f g : Z → ℝ} (hf : Integrable f μ) (ht : Measurable (Function.uncurry T))
    (h : ∀ᵐ k ∂ν, μ.map (T k) = μ) (h0 : 0 ≤ᵐ[μ] g)
    (hg : ∀ᵐ z ∂μ, g z ≤ ∫ k, f (T k z) ∂ν) :
    ∫ z, g z ∂μ ≤ ∫ z, f z ∂μ := by
  obtain ⟨hi, he⟩ := integral_comp_skewProduct ht h (hf.comp_snd ν)
  refine (integral_mono_of_nonneg h0 hi hg).trans_eq ?_
  simpa [integral_const, Measure.real] using he

end SkewProduct

/-- Pulling a measurable nonnegative integrand back along the right coordinate
preserves its lower integral against the corresponding product measures. Only the
right measure must be s-finite. -/
theorem lintegral_prod_map_right
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) {ν : Measure β} [SFinite ν] (g : β → γ) (hg : Measurable g)
    (F : α × γ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂μ.prod (ν.map g)) =
      ∫⁻ z, F (z.1, g z.2) ∂μ.prod ν := by
  have hcomp : Measurable (fun z : α × β ↦ F (z.1, g z.2)) :=
    hF.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  calc
    (∫⁻ z, F z ∂μ.prod (ν.map g)) =
        ∫⁻ x, ∫⁻ y, F (x, y) ∂ν.map g ∂μ :=
      lintegral_prod F hF.aemeasurable
    _ = ∫⁻ x, ∫⁻ y, F (x, g y) ∂ν ∂μ := by
      apply lintegral_congr
      intro x
      exact lintegral_map (hF.comp measurable_prodMk_left) hg
    _ = ∫⁻ z, F (z.1, g z.2) ∂μ.prod ν :=
      (lintegral_prod _ hcomp.aemeasurable).symm

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-- The right-coordinate pushforward formula also holds for an a.e. measurable map. -/
protected theorem Internal.lintegral_prod_map_right_ae
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) {ν : Measure β} [SFinite ν] (g : β → γ) (hg : AEMeasurable g ν)
    (F : α × γ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂μ.prod (ν.map g)) =
      ∫⁻ z, F (z.1, g z.2) ∂μ.prod ν := by
  rw [Measure.map_congr hg.ae_eq_mk]
  refine (MeasureTheory.lintegral_prod_map_right μ _ hg.measurable_mk F hF).trans ?_
  apply lintegral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)).ae hg.ae_eq_mk.symm] with z hz
  rw [hz]

/-- An integrable real-valued function on the Lebesgue plane has almost everywhere
integrable sections in both variables and integrable iterated-integral functions. -/
lemma integrable_sections_and_iterated_integrals_R2
    (f : ℝ × ℝ → ℝ)
    (hf_int : Integrable f) :
    (∀ᵐ x : ℝ ∂(volume : Measure ℝ), Integrable (fun y : ℝ => f (x, y))) ∧
    (∀ᵐ y : ℝ ∂(volume : Measure ℝ), Integrable (fun x : ℝ => f (x, y))) ∧
    Integrable (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    Integrable (fun y : ℝ => ∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) := by
  have hf_prod : Integrable f ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa [Measure.volume_eq_prod] using hf_int
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hf_prod.prod_right_ae
  · simpa using hf_prod.prod_left_ae
  · simpa using hf_prod.integral_prod_left
  · simpa using hf_prod.integral_prod_right

/-- The integral of an integrable real-valued function on the Lebesgue plane equals
its first iterated integral, and its two iterated integrals agree. -/
lemma fubini_equalities_R2
    (f : ℝ × ℝ → ℝ)
    (hf_int : Integrable f) :
    (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
      (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
  have hf_prod : Integrable f ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa [Measure.volume_eq_prod] using hf_int
  have h_prod_eq_xy :
      (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
        (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
    simpa [Measure.volume_eq_prod] using integral_prod f hf_prod
  have h_prod_eq_yx :
      (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
        (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
    simpa [Measure.volume_eq_prod] using integral_prod_symm f hf_prod
  have h_xy_eq_yx :
      (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
        (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) :=
    h_prod_eq_xy.symm.trans h_prod_eq_yx
  exact ⟨h_prod_eq_xy, h_xy_eq_yx⟩

/-- If the absolute value of a real-valued function on the Lebesgue plane is
integrable, both iterated integrals of its absolute value equal its product integral. -/
lemma integral_abs_iterated_equalities_R2
    (f : ℝ × ℝ → ℝ)
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)) :
    (∫ x : ℝ, (∫ y : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) ∧
    (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) =
      (∫ y : ℝ, (∫ x : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
  have habs_prod : Integrable (fun z : ℝ × ℝ => |f z|) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa [Measure.volume_eq_prod] using hfin
  have h_prod_eq_xy_abs :
      (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) =
        (∫ x : ℝ, (∫ y : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
    simpa [Measure.volume_eq_prod] using integral_prod (fun z : ℝ × ℝ => |f z|) habs_prod
  have h_prod_eq_yx_abs :
      (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) =
        (∫ y : ℝ, (∫ x : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
    simpa [Measure.volume_eq_prod] using integral_prod_symm (fun z : ℝ × ℝ => |f z|) habs_prod
  exact ⟨h_prod_eq_xy_abs.symm, h_prod_eq_yx_abs⟩

/-- An almost everywhere measurable real-valued function on the Lebesgue plane
with integrable absolute value has almost everywhere integrable sections, integrable
iterated-integral functions, and equal product and iterated integrals for both the
function and its absolute value. -/
theorem fubini_tonelli_absolutely_integrable_R2
    (f : ℝ × ℝ → ℝ)
    (hf_meas : AEMeasurable f (volume : Measure (ℝ × ℝ)))
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)) :
    (∀ᵐ x : ℝ ∂(volume : Measure ℝ), Integrable (fun y : ℝ => f (x, y))) ∧
    (∀ᵐ y : ℝ ∂(volume : Measure ℝ), Integrable (fun x : ℝ => f (x, y))) ∧
    Integrable (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    Integrable (fun y : ℝ => ∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
      (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) ∧
    (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) =
      (∫ y : ℝ, (∫ x : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) :=
by
  have hnorm : Integrable (fun z : ℝ × ℝ => ‖f z‖) := by
    simpa [Real.norm_eq_abs] using hfin
  have hf_int : Integrable f :=
    (integrable_norm_iff hf_meas.aestronglyMeasurable).1 hnorm
  have h_sections :
      (∀ᵐ x : ℝ ∂(volume : Measure ℝ), Integrable (fun y : ℝ => f (x, y))) ∧
      (∀ᵐ y : ℝ ∂(volume : Measure ℝ), Integrable (fun x : ℝ => f (x, y))) ∧
      Integrable (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
      Integrable (fun y : ℝ => ∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) :=
    integrable_sections_and_iterated_integrals_R2 f hf_int
  have h_fubini :
      (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
        (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) ∧
      (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
        (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) :=
    fubini_equalities_R2 f hf_int
  have h_tonelli_abs :
      (∫ x : ℝ, (∫ y : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
        (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) ∧
      (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) =
        (∫ y : ℝ, (∫ x : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) :=
    integral_abs_iterated_equalities_R2 f hfin
  rcases h_sections with ⟨h_sec_x, h_sec_y, h_int_x, h_int_y⟩
  rcases h_fubini with ⟨h_prod_eq_xy, h_xy_eq_yx⟩
  rcases h_tonelli_abs with ⟨h_abs_xy_eq_prod, h_abs_prod_eq_yx⟩
  exact ⟨h_sec_x, h_sec_y, h_int_x, h_int_y, h_prod_eq_xy, h_xy_eq_yx, h_abs_xy_eq_prod,
    h_abs_prod_eq_yx⟩

/-- An almost everywhere measurable real-valued function on the Lebesgue plane
with integrable absolute value has almost everywhere integrable sections in each
variable, integrable iterated-integral functions, and both iterated integrals equal
the product integral. -/
theorem fubini_theorem_R2
    (f : ℝ × ℝ → ℝ)
    (hf_meas : AEMeasurable f (volume : Measure (ℝ × ℝ)))
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)) :
    (∀ᵐ x : ℝ ∂(volume : Measure ℝ), Integrable (fun y : ℝ => f (x, y))) ∧
    Integrable (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    (∀ᵐ y : ℝ ∂(volume : Measure ℝ), Integrable (fun x : ℝ => f (x, y))) ∧
    Integrable (fun y : ℝ => ∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) ∧
    (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
      (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
  rcases fubini_tonelli_absolutely_integrable_R2 f hf_meas hfin with
    ⟨h_sec_x, h_sec_y, h_int_x, h_int_y, h_prod_eq_xy, h_xy_eq_yx, _, _⟩
  have h_xy_eq_prod :
      (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
        (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) :=
    h_prod_eq_xy.symm
  have h_prod_eq_yx :
      (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
        (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) :=
    h_prod_eq_xy.trans h_xy_eq_yx
  exact ⟨h_sec_x, h_int_x, h_sec_y, h_int_y, h_xy_eq_prod, h_prod_eq_yx⟩

end MeasureTheory
