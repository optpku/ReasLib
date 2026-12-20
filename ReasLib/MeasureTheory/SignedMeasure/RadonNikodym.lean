/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Radon–Nikodym densities for signed measures

A signed measure has a real integrable density with respect to a σ-finite
measure exactly when it vanishes on every null set of the base measure.
The theorem identifies this condition with vector-measure absolute
continuity and takes the signed Radon–Nikodym derivative as the density.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 7.
-/

public section

open scoped MeasureTheory

namespace MeasureTheory.SignedMeasure

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

open VectorMeasure

/-- A signed measure is absolutely continuous with respect to the vector measure associated to
`μ` if and only if it vanishes on every `μ`-null set. -/
private theorem absolutelyContinuous_iff_forall_apply_eq_zero (φ : SignedMeasure Ω)
    (μ : Measure Ω) :
    φ ≪ᵥ μ.toENNRealVectorMeasure ↔
      ∀ A : Set Ω, μ A = 0 → φ A = 0 := by
  simpa [ennrealToMeasure_toENNRealVectorMeasure] using
    (AbsolutelyContinuous.ennrealToMeasure :
      (∀ ⦃s : Set Ω⦄, (μ.toENNRealVectorMeasure).ennrealToMeasure s = 0 → φ s = 0) ↔
        φ ≪ᵥ μ.toENNRealVectorMeasure).symm

/-- For a σ-finite measure `μ`, a signed measure `φ` is absolutely continuous with respect to
`μ` if and only if it has a real-valued `μ`-integrable density `f` with `μ.withDensityᵥ f = φ`.
In the forward direction, the canonical density is `φ.rnDeriv μ`. -/
theorem absolutelyContinuous_iff_exists_integrable_density (μ : Measure Ω) [SigmaFinite μ]
    (φ : SignedMeasure Ω) :
    φ ≪ᵥ μ.toENNRealVectorMeasure ↔
      ∃ f : Ω → ℝ, Integrable f μ ∧ μ.withDensityᵥ f = φ := by
  constructor
  · intro hφ
    refine ⟨φ.rnDeriv μ, integrable_rnDeriv φ μ, ?_⟩
    exact (absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq φ μ).mp hφ
  · rintro ⟨f, hf, rfl⟩
    exact Measure.withDensityᵥ_absolutelyContinuous μ f

/-- For a σ-finite measure `μ`, a signed measure `φ` vanishes on every `μ`-null set if and only if
it has a real-valued `μ`-integrable density `f` with `μ.withDensityᵥ f = φ`. -/
theorem vanishes_on_null_iff_exists_integrable_density (μ : Measure Ω) [SigmaFinite μ]
    (φ : SignedMeasure Ω) :
    (∀ A : Set Ω, μ A = 0 → φ A = 0) ↔
      ∃ f : Ω → ℝ, Integrable f μ ∧ μ.withDensityᵥ f = φ := by
  rw [← absolutelyContinuous_iff_exists_integrable_density μ φ]
  exact (absolutelyContinuous_iff_forall_apply_eq_zero φ μ).symm

end MeasureTheory.SignedMeasure
