/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Radon–Nikodym densities

For σ-finite measures, absolute continuity is equivalent to the existence
of a measurable density, and any such density agrees almost everywhere
with the Radon–Nikodym derivative. The module expresses the derivative
relative to `μ` using the density relative to `μ + ν`.

On a countable space with measurable singletons, the derivative relative
to counting measure is the singleton mass, and the derivative relative
to another σ-finite measure is almost everywhere a ratio of singleton
masses. The module also gives a vanishing result on restrictions to
null sets of the differentiated measure.
-/

public section

open scoped MeasureTheory ENNReal

namespace MeasureTheory.Measure

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For two σ-finite measures `μ` and `ν`, there is a measurable density `f` with
`μ.withDensity f = ν` if and only if `ν` is absolutely continuous with respect to `μ`. -/
theorem exists_density_iff_absolutelyContinuous {μ ν : Measure Ω} [SigmaFinite μ] [SigmaFinite ν] :
    (∃ f : Ω → ℝ≥0∞, Measurable f ∧ μ.withDensity f = ν) ↔ ν ≪ μ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, -, rfl⟩
    exact withDensity_absolutelyContinuous μ f
  · intro hνμ
    exact ⟨ν.rnDeriv μ, measurable_rnDeriv ν μ, withDensity_rnDeriv_eq ν μ hνμ⟩

/-- For two σ-finite measures, the Radon–Nikodym density of `μ` with respect to `μ + ν`
is one minus the density of `ν` with respect to the same sum, `μ`-almost everywhere. -/
private theorem rnDeriv_add_compl (μ ν : Measure Ω) [SigmaFinite μ] [SigmaFinite ν] :
    μ.rnDeriv (μ + ν) =ᵐ[μ] fun x ↦ 1 - ν.rnDeriv (μ + ν) x := by
  have h_add : (μ + ν).rnDeriv (μ + ν) =ᵐ[μ] μ.rnDeriv (μ + ν) + ν.rnDeriv (μ + ν) :=
    (ae_add_measure_iff.mp (rnDeriv_add' μ ν (μ + ν))).1
  have h_one : (μ + ν).rnDeriv (μ + ν) =ᵐ[μ] 1 :=
    (ae_add_measure_iff.mp (μ + ν).rnDeriv_self).1
  filter_upwards [h_add, h_one] with x hx_add hx_one
  rw [hx_one, Pi.add_apply] at hx_add
  exact ENNReal.eq_sub_of_add_eq' (by simp) hx_add.symm

/-- For σ-finite measures `μ` and `ν` and the canonical density `f = dν/d(μ + ν)`,
one has `dν/dμ = f / (1 - f)` `μ`-almost everywhere. -/
theorem rnDeriv_eq_div_one_sub_rnDeriv_add {μ ν : Measure Ω} [SigmaFinite μ] [SigmaFinite ν] :
    ν.rnDeriv μ =ᵐ[μ] fun ω ↦ ν.rnDeriv (μ + ν) ω / (1 - ν.rnDeriv (μ + ν) ω) := by
  -- In the two-density ratio, the derivatives relative to μ + ν sum to one.
  have h_ratio : ν.rnDeriv μ =ᵐ[μ] fun x ↦ ν.rnDeriv (μ + ν) x / μ.rnDeriv (μ + ν) x := by
    simpa [add_comm] using ν.rnDeriv_eq_div_rnDeriv_add μ
  refine h_ratio.trans ?_
  filter_upwards [rnDeriv_add_compl μ ν] with x hx
  rw [hx]

/-- A measurable density of `ν` with respect to a σ-finite measure `μ` agrees
`μ`-almost everywhere with the Radon–Nikodym derivative `ν.rnDeriv μ`. -/
theorem ae_eq_rnDeriv_of_withDensity_eq {μ ν : Measure Ω} [SigmaFinite μ]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (h_density : μ.withDensity f = ν) :
    f =ᵐ[μ] ν.rnDeriv μ := by
  rw [← h_density]
  exact (Measure.rnDeriv_withDensity μ hf).symm

/-- Every measure is absolutely continuous with respect to counting measure, whose only
null set is the empty set. -/
private theorem absolutelyContinuous_count (μ : Measure Ω) : μ ≪ count := by
  refine AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  rw [count_eq_zero_iff] at hs0
  rw [hs0, measure_empty]

section Discrete

variable [Countable Ω] [MeasurableSingletonClass Ω]

/-- On a countable measurable space with measurable singletons, the Radon–Nikodym derivative
of a measure with respect to counting measure equals its singleton mass at each point. -/
theorem rnDeriv_count_apply (μ : Measure Ω) (x : Ω) :
    μ.rnDeriv count x = μ {x} := by
  have hμ : count.withDensity (fun y : Ω ↦ μ {y}) = μ := by
    rw [count_withDensity, sum_smul_dirac]
  have h := rnDeriv_withDensity count (measurable_of_countable (fun y : Ω ↦ μ {y}))
  rw [hμ] at h
  exact ae_count_iff.mp h x

/-- For two σ-finite measures on a countable measurable space with measurable singletons, the
Radon–Nikodym derivative is the ratio of their singleton masses almost everywhere with respect
to the reference measure. -/
theorem rnDeriv_ae_eq_singleton_ratio (μ ν : Measure Ω) [SigmaFinite μ] [SigmaFinite ν] :
    μ.rnDeriv ν =ᵐ[ν] fun x ↦ μ {x} / ν {x} := by
  -- Express both densities relative to counting measure as singleton masses.
  filter_upwards [rnDeriv_eq_div (absolutelyContinuous_count μ) (absolutelyContinuous_count ν)]
    with x hx
  simpa only [rnDeriv_count_apply] using hx

end Discrete

end MeasureTheory.Measure

open Set Filter

/-- If `A` is `μ`-null, the Radon–Nikodym derivative of `μ` with respect to a σ-finite
measure `ν` vanishes `ν.restrict A`-almost everywhere. -/
theorem MeasureTheory.Measure.rnDeriv_ae_eq_zero_restrict_of_measure_zero
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [Measure.HaveLebesgueDecomposition μ ν] [SigmaFinite ν]
    {A : Set α} (hA_null : μ A = 0) :
    μ.rnDeriv ν =ᵐ[ν.restrict A] 0 := by
  -- The null set hypothesis makes `μ` singular with respect to `ν.restrict A`.
  have hrestrict : ν.restrict A ≪ ν := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  refine Measure.rnDeriv_eq_zero_of_mutuallySingular ?_ hrestrict
  let s := toMeasurable μ A
  refine Measure.MutuallySingular.mk (s := s) (t := sᶜ) ?_ ?_ ?_
  · simpa [s] using (measure_toMeasurable (μ := μ) A).trans hA_null
  · rw [Measure.restrict_apply (measurableSet_toMeasurable μ A).compl]
    have hs : A ⊆ s := subset_toMeasurable μ A
    have : sᶜ ∩ A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.1 (hs hx.2)
    rw [this, measure_empty]
  · intro x _
    by_cases hx : x ∈ s
    · exact Or.inl hx
    · exact Or.inr hx
