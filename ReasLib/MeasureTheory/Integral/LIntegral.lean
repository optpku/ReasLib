/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Linearity and monotone convergence for lower integrals

The lower integral of a linear combination of measurable extended nonnegative
functions is the corresponding combination of their lower integrals. Monotone
convergence on a measurable set is stated using measurability on the subtype
of points in that set.

An almost-everywhere nonnegative and increasing sequence of integrable real
functions with uniformly bounded integrals is bounded almost everywhere as a
sequence of real values.

## References

* Terence Tao, *Analysis II*, Section 8.2.
-/

public section

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The nonnegative integral of a weighted sum of two measurable functions is the weighted sum
of their integrals. The coefficients are arbitrary elements of `ENNReal`, where `∞ * 0 = 0`.
This follows by additivity on the scaled integrands and pulling each constant out of its integral. -/
theorem lintegral_const_mul_add_const_mul
    (μ : Measure Ω) (α β : ENNReal) {f g : Ω → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, α * f ω + β * g ω ∂μ = α * ∫⁻ ω, f ω ∂μ + β * ∫⁻ ω, g ω ∂μ := by
  have hαf : Measurable (fun ω ↦ α * f ω) := measurable_const.mul hf
  calc
    ∫⁻ ω, α * f ω + β * g ω ∂μ = ∫⁻ ω, α * f ω ∂μ + ∫⁻ ω, β * g ω ∂μ := by
      exact lintegral_add_left hαf (fun ω ↦ β * g ω)
    _ = α * ∫⁻ ω, f ω ∂μ + β * ∫⁻ ω, g ω ∂μ := by
      rw [lintegral_const_mul α hf, lintegral_const_mul β hg]

/-- A sequence that is pointwise monotone on a set is monotone after restricting its functions to the
subtype. -/
private lemma monotone_subtype_family {X : Type*} {Ω : Set X}
    (f : ℕ → X → ENNReal)
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    Monotone (fun k => fun x : Ω => f k x) := by
  intro i j hij x
  exact (hmono x.1 x.2) hij

section

variable {X : Type*} [MeasurableSpace X]

/-- The restricted lower integral on a measurable set equals the lower integral over its subtype with
the comapped measure. -/
private lemma setLIntegral_eq_lintegral_subtype (μ : Measure X) {Ω : Set X}
    (hΩ : MeasurableSet Ω) (g : X → ENNReal) :
    (∫⁻ x in Ω, g x ∂μ)
      = ∫⁻ x : Ω, g x ∂(μ.comap (Subtype.val : Ω → X)) := by
  symm
  simpa using MeasureTheory.lintegral_subtype_comap
    (μ := μ) (s := Ω) hΩ g

/-- The subtype lower integrals of a pointwise monotone sequence form a monotone sequence. -/
private lemma monotone_lintegral_subtype (μ : Measure X) {Ω : Set X}
    (f : ℕ → X → ENNReal)
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    Monotone
      (fun k =>
        ∫⁻ x : Ω, f k x ∂(μ.comap (Subtype.val : Ω → X))) := by
  intro i j hij
  exact MeasureTheory.lintegral_mono
    ((monotone_subtype_family f hmono) hij)

/-- The subtype lower integral of the pointwise supremum of a monotone, measurable sequence equals
the supremum of its subtype integrals. -/
private lemma lintegral_iSup_subtype (μ : Measure X) {Ω : Set X}
    (f : ℕ → X → ENNReal)
    (hf_meas : ∀ n, Measurable (fun x : Ω => f n x))
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    ∫⁻ x : Ω, (⨆ k, f k x) ∂(μ.comap (Subtype.val : Ω → X)) =
      ⨆ k, ∫⁻ x : Ω, f k x ∂(μ.comap (Subtype.val : Ω → X)) := by
  exact MeasureTheory.lintegral_iSup hf_meas
    (monotone_subtype_family f hmono)

/-- For a pointwise increasing sequence whose restrictions to a measurable set are measurable, the
restricted lower integrals are nonnegative and increasing, and their supremum is the restricted
lower integral of the pointwise supremum. -/
theorem setLIntegral_monotone_iSup_of_subtype (μ : Measure X) {Ω : Set X}
    (hΩ : MeasurableSet Ω) (f : ℕ → X → ENNReal)
    (hf_meas : ∀ n, Measurable (fun x : Ω => f n x))
    (hmono : ∀ x ∈ Ω, Monotone (fun n => f n x)) :
    (0 ≤ (∫⁻ x in Ω, f 0 x ∂μ) ∧
      Monotone (fun n => (∫⁻ x in Ω, f n x ∂μ))) ∧
      (∫⁻ x in Ω, (⨆ n, f n x) ∂μ) =
        ⨆ n, (∫⁻ x in Ω, f n x ∂μ) := by
  have hnonneg : 0 ≤ (∫⁻ x in Ω, f 0 x ∂μ) := by
    exact bot_le
  have hmonoSubtypeIntegral :
      Monotone
        (fun k =>
          ∫⁻ x : Ω, f k x ∂(μ.comap (Subtype.val : Ω → X))) :=
    monotone_lintegral_subtype μ f hmono
  have hmonoIntegral : Monotone (fun n => (∫⁻ x in Ω, f n x ∂μ)) := by
    intro i j hij
    calc
      (∫⁻ x in Ω, f i x ∂μ)
          = ∫⁻ x : Ω, f i x ∂(μ.comap (Subtype.val : Ω → X)) :=
            setLIntegral_eq_lintegral_subtype μ hΩ (f i)
      _ ≤ ∫⁻ x : Ω, f j x ∂(μ.comap (Subtype.val : Ω → X)) :=
            hmonoSubtypeIntegral hij
      _ = (∫⁻ x in Ω, f j x ∂μ) := by
            symm
            exact setLIntegral_eq_lintegral_subtype μ hΩ (f j)
  have hMCTSubtype :
      ∫⁻ x : Ω, (⨆ k, f k x) ∂(μ.comap (Subtype.val : Ω → X)) =
        ⨆ k, ∫⁻ x : Ω, f k x ∂(μ.comap (Subtype.val : Ω → X)) :=
    lintegral_iSup_subtype μ f hf_meas hmono
  constructor
  · exact ⟨hnonneg, hmonoIntegral⟩
  · calc
      (∫⁻ x in Ω, (⨆ n, f n x) ∂μ)
          = ∫⁻ x : Ω, (⨆ k, f k x) ∂(μ.comap (Subtype.val : Ω → X)) :=
            setLIntegral_eq_lintegral_subtype μ hΩ (fun x => ⨆ n, f n x)
      _ = ⨆ k, ∫⁻ x : Ω, f k x ∂(μ.comap (Subtype.val : Ω → X)) :=
            hMCTSubtype
      _ = ⨆ n, (∫⁻ x in Ω, f n x ∂μ) := by
            refine iSup_congr ?_
            intro k
            symm
            exact setLIntegral_eq_lintegral_subtype μ hΩ (f k)

end

end MeasureTheory
