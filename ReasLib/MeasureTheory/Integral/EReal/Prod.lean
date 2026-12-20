/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.EReal
public import Mathlib.MeasureTheory.Measure.Prod
import ReasLib.MeasureTheory.BorelSpace.EReal
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Fubini's theorem for signed extended real integrals

An integrable extended real function on a product has integrable
sections almost everywhere when the second measure is s-finite.
The section integrals are measurable, and the signed integral over
the product agrees with the iterated integral. If both measures are
s-finite, the order of integration can be reversed.
-/

public section

open scoped ENNReal

namespace MeasureTheory.EReal

universe u v

variable {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ × Ω₂ → EReal}

/-- If an extended-real-valued function is integrable for a product measure with s-finite
second factor, its right sections are integrable for almost every first coordinate. -/
theorem Integrable.prod_right_ae [SFinite μ₂]
    (hf : Integrable f (μ₁.prod μ₂)) :
    ∀ᵐ ω₁ ∂μ₁, Integrable (fun ω₂ ↦ f (ω₁, ω₂)) μ₂ := by
  obtain ⟨hf_meas, hf_abs⟩ := integrable_iff.mp hf
  have h_abs_meas : Measurable (fun z ↦ (f z).abs) :=
    hf_meas.ereal_abs
  have h_section_meas : Measurable (fun ω₁ ↦ ∫⁻ ω₂, (f (ω₁, ω₂)).abs ∂μ₂) := by
    simpa using h_abs_meas.lintegral_prod_right'
  have h_outer_ne_top : ∫⁻ ω₁, ∫⁻ ω₂, (f (ω₁, ω₂)).abs ∂μ₂ ∂μ₁ ≠ ∞ := by
    rw [← lintegral_prod (fun z ↦ (f z).abs) h_abs_meas.aemeasurable]
    exact ne_of_lt hf_abs
  filter_upwards [ae_lt_top h_section_meas h_outer_ne_top] with ω₁ hω₁
  exact integrable_iff.mpr ⟨hf_meas.comp measurable_prodMk_left, hω₁⟩

/-- If an extended-real-valued function is integrable for a product of two s-finite measures,
its left sections are integrable for almost every second coordinate. -/
theorem Integrable.prod_left_ae [SFinite μ₁] [SFinite μ₂]
    (hf : Integrable f (μ₁.prod μ₂)) :
    ∀ᵐ ω₂ ∂μ₂, Integrable (fun ω₁ ↦ f (ω₁, ω₂)) μ₁ := by
  obtain ⟨hf_meas, hf_abs⟩ := integrable_iff.mp hf
  have h_abs_meas : Measurable (fun z ↦ (f z).abs) :=
    hf_meas.ereal_abs
  have h_section_meas : Measurable (fun ω₂ ↦ ∫⁻ ω₁, (f (ω₁, ω₂)).abs ∂μ₁) := by
    simpa using h_abs_meas.lintegral_prod_left'
  have h_outer_ne_top : ∫⁻ ω₂, ∫⁻ ω₁, (f (ω₁, ω₂)).abs ∂μ₁ ∂μ₂ ≠ ∞ := by
    rw [← lintegral_prod_symm' (fun z : Ω₁ × Ω₂ ↦ (f z).abs) h_abs_meas]
    exact ne_of_lt hf_abs
  filter_upwards [ae_lt_top h_section_meas h_outer_ne_top] with ω₂ hω₂
  exact integrable_iff.mpr ⟨hf_meas.comp measurable_prodMk_right, hω₂⟩

/-- For a product-integrable extended-real-valued function and an s-finite second measure,
the signed representative of the right section integral is measurable. The representative
is the difference of the positive and negative lower integrals cast to the extended reals. -/
theorem Integrable.measurable_sectionIntegral_right [SFinite μ₂]
    (hf : Integrable f (μ₁.prod μ₂)) :
    Measurable (fun ω₁ ↦
      (((∫⁻ ω₂, (f (ω₁, ω₂)).toENNReal ∂μ₂) : EReal) -
        ((∫⁻ ω₂, (-f (ω₁, ω₂)).toENNReal ∂μ₂) : EReal))) := by
  have h_pos : Measurable (fun ω₁ ↦ ∫⁻ ω₂, (f (ω₁, ω₂)).toENNReal ∂μ₂) := by
    simpa using hf.1.ereal_toENNReal.lintegral_prod_right'
  have h_neg : Measurable (fun ω₁ ↦ ∫⁻ ω₂, (-f (ω₁, ω₂)).toENNReal ∂μ₂) := by
    simpa using hf.1.neg.ereal_toENNReal.lintegral_prod_right'
  exact h_pos.coe_ereal_ennreal.sub h_neg.coe_ereal_ennreal

/-- For a product-integrable extended-real-valued function and an s-finite first measure,
the signed representative of the left section integral is measurable. The representative
is the difference of the positive and negative lower integrals cast to the extended reals. -/
theorem Integrable.measurable_sectionIntegral_left [SFinite μ₁]
    (hf : Integrable f (μ₁.prod μ₂)) :
    Measurable (fun ω₂ ↦
      (((∫⁻ ω₁, (f (ω₁, ω₂)).toENNReal ∂μ₁) : EReal) -
        ((∫⁻ ω₁, (-f (ω₁, ω₂)).toENNReal ∂μ₁) : EReal))) := by
  have h_pos : Measurable (fun ω₂ ↦ ∫⁻ ω₁, (f (ω₁, ω₂)).toENNReal ∂μ₁) := by
    simpa using hf.1.ereal_toENNReal.lintegral_prod_left'
  have h_neg : Measurable (fun ω₂ ↦ ∫⁻ ω₁, (-f (ω₁, ω₂)).toENNReal ∂μ₁) := by
    simpa using hf.1.neg.ereal_toENNReal.lintegral_prod_left'
  exact h_pos.coe_ereal_ennreal.sub h_neg.coe_ereal_ennreal

/-- For a product-integrable extended-real-valued function and an s-finite second measure,
almost every right section is integrable and its defined signed integral agrees with
the representative given by the difference of its positive and negative lower integrals. -/
theorem Integrable.ae_eq_integralOfDefined_right [SFinite μ₂]
    (hf : Integrable f (μ₁.prod μ₂)) :
    ∀ᵐ ω₁ ∂μ₁,
      ∃ hω₁ : Integrable (fun ω₂ ↦ f (ω₁, ω₂)) μ₂,
        (((∫⁻ ω₂, (f (ω₁, ω₂)).toENNReal ∂μ₂) : EReal) -
          ((∫⁻ ω₂, (-f (ω₁, ω₂)).toENNReal ∂μ₂) : EReal)) =
            integralOfDefined (fun ω₂ ↦ f (ω₁, ω₂)) μ₂ hω₁.defined := by
  filter_upwards [hf.prod_right_ae] with ω₁ hω₁
  exact ⟨hω₁, by rw [integralOfDefined_def]⟩

/-- For an extended-real-valued function integrable for a product of two s-finite measures,
almost every left section is integrable and its defined signed integral agrees with
the representative given by the difference of its positive and negative lower integrals. -/
theorem Integrable.ae_eq_integralOfDefined_left [SFinite μ₁] [SFinite μ₂]
    (hf : Integrable f (μ₁.prod μ₂)) :
    ∀ᵐ ω₂ ∂μ₂,
      ∃ hω₂ : Integrable (fun ω₁ ↦ f (ω₁, ω₂)) μ₁,
        (((∫⁻ ω₁, (f (ω₁, ω₂)).toENNReal ∂μ₁) : EReal) -
          ((∫⁻ ω₁, (-f (ω₁, ω₂)).toENNReal ∂μ₁) : EReal)) =
            integralOfDefined (fun ω₁ ↦ f (ω₁, ω₂)) μ₁ hω₂.defined := by
  filter_upwards [hf.prod_left_ae] with ω₂ hω₂
  exact ⟨hω₂, by rw [integralOfDefined_def]⟩

/-- For a product-integrable extended-real-valued function and an s-finite second measure,
the signed product integral is the difference of the iterated lower integrals of the
positive and negative parts, integrating against the second measure first. The signed
section representative agrees almost everywhere with the defined section integral by
`Integrable.ae_eq_integralOfDefined_right`. -/
theorem integralOfDefined_prod [SFinite μ₂]
    (hf : Integrable f (μ₁.prod μ₂)) :
    integralOfDefined f (μ₁.prod μ₂) hf.defined =
      (((∫⁻ ω₁, ∫⁻ ω₂, (f (ω₁, ω₂)).toENNReal ∂μ₂ ∂μ₁) : EReal) -
        ((∫⁻ ω₁, ∫⁻ ω₂, (-f (ω₁, ω₂)).toENNReal ∂μ₂ ∂μ₁) : EReal)) := by
  rw [integralOfDefined_def]
  rw [lintegral_prod (fun z ↦ (f z).toENNReal) hf.1.ereal_toENNReal.aemeasurable,
    lintegral_prod (fun z ↦ (-f z).toENNReal) hf.1.neg.ereal_toENNReal.aemeasurable]

/-- For an extended-real-valued function integrable for a product of two s-finite measures,
the signed product integral is the difference of the iterated lower integrals of the
positive and negative parts, integrating against the first measure first. The signed
section representative agrees almost everywhere with the defined section integral by
`Integrable.ae_eq_integralOfDefined_left`. -/
theorem integralOfDefined_prod_symm [SFinite μ₁] [SFinite μ₂]
    (hf : Integrable f (μ₁.prod μ₂)) :
    integralOfDefined f (μ₁.prod μ₂) hf.defined =
      (((∫⁻ ω₂, ∫⁻ ω₁, (f (ω₁, ω₂)).toENNReal ∂μ₁ ∂μ₂) : EReal) -
        ((∫⁻ ω₂, ∫⁻ ω₁, (-f (ω₁, ω₂)).toENNReal ∂μ₁ ∂μ₂) : EReal)) := by
  rw [integralOfDefined_def]
  rw [lintegral_prod_symm' (fun z ↦ (f z).toENNReal) hf.1.ereal_toENNReal,
    lintegral_prod_symm' (fun z ↦ (-f z).toENNReal) hf.1.neg.ereal_toENNReal]

end MeasureTheory.EReal
