module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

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

end MeasureTheory.Measure
