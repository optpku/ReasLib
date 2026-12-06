/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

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

open scoped ENNReal in
/-- An almost surely nonnegative and increasing sequence of integrable real
functions with uniformly bounded integrals has almost surely bounded paths. -/
lemma ae_bddAbove_range_of_nonneg_mono_integral_bounded {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hInt : ∀ n, Integrable (f n) μ)
    (hNonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    (hMono : ∀ᵐ ω ∂μ, Monotone fun n => f n ω)
    (C : ℝ) (hC : ∀ n, (∫ ω, f n ω ∂μ) ≤ C) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ f n ω) := by
  let g : ℕ → Ω → ENNReal := fun n ω ↦ ENNReal.ofReal (f n ω)
  have hGMeas : ∀ n, AEMeasurable (g n) μ := by
    intro n
    exact (hInt n).1.aemeasurable.ennreal_ofReal
  have hGMono : ∀ᵐ ω ∂μ, Monotone fun n => g n ω := by
    filter_upwards [hMono] with ω hω n m hnm
    exact ENNReal.ofReal_le_ofReal (hω hnm)
  have hLint :
      ∀ n, ∫⁻ ω, g n ω ∂μ ≤ ENNReal.ofReal C := by
    intro n
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hInt n) (hNonneg n)]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hSupInt :
      ∫⁻ ω, ⨆ n, g n ω ∂μ ≤ ENNReal.ofReal C := by
    rw [MeasureTheory.lintegral_iSup' hGMeas hGMono]
    exact iSup_le hLint
  have hSupFinite :
      ∀ᵐ ω ∂μ, (⨆ n, g n ω) < ⊤ := by
    exact MeasureTheory.ae_lt_top' (AEMeasurable.iSup hGMeas)
      (ne_top_of_le_ne_top (by simp) hSupInt)
  filter_upwards [hSupFinite] with ω hω
  refine ⟨(⨆ n, g n ω).toReal, ?_⟩
  rintro y ⟨n, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 (le_iSup (fun m ↦ g m ω) n)

end MeasureTheory

open MeasureTheory in
open scoped ENNReal in
/-- If `f` is bounded pointwise by `M` on `(a, b]`, its lower integral over that interval
with respect to volume is at most the interval length times `M`. -/
lemma setLIntegral_Ioc_le_length_mul_sup {f : ℝ → ℝ≥0∞} {a b : ℝ} {M : ℝ≥0∞}
    (hf : ∀ x ∈ Set.Ioc a b, f x ≤ M) :
    ∫⁻ x in Set.Ioc a b, f x ≤ ENNReal.ofReal (b - a) * M := by
  calc ∫⁻ x in Set.Ioc a b, f x
      ≤ ∫⁻ x in Set.Ioc a b, M := setLIntegral_mono' measurableSet_Ioc hf
    _ = M * volume (Set.Ioc a b) := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    _ = M * ENNReal.ofReal (b - a) := by congr 1; rw [Real.volume_Ioc]
    _ = ENNReal.ofReal (b - a) * M := mul_comm _ _
