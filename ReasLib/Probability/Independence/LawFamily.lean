/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.HasLawExists

/-!
# Realizing prescribed laws by independent random variables

`IndependentRealLawFamily` records a finite family of measurable real-valued
random variables on a common probability space, together with their prescribed
laws and mutual independence. Every finite family of real probability measures
admits such a realization.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- A family `X : Fin n → Ω → ℝ` under a measure `P` realizes the laws `μ` when each coordinate is
measurable, has law `μ i`, the family is independent, and `P` is a probability measure. -/
structure IndependentRealLawFamily {Ω : Type} [MeasurableSpace Ω] (n : ℕ)
    (μ : Fin n → Measure ℝ) (P : Measure Ω) (X : Fin n → Ω → ℝ) : Prop where
  measurable : ∀ i, Measurable (X i)
  hasLaw : ∀ i, HasLaw (X i) (μ i) P
  indep : iIndepFun X P
  isProbabilityMeasure : IsProbabilityMeasure P

/-- Constructs a realization from coordinate measurability, the prescribed coordinate laws,
mutual independence, and a probability measure on the common space. -/
def IndependentRealLawFamily.ofSpec {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {μ : Fin n → Measure ℝ} {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (h : (∀ i, Measurable (X i)) ∧ (∀ i, HasLaw (X i) (μ i) P) ∧
      iIndepFun X P ∧ IsProbabilityMeasure P) : IndependentRealLawFamily n μ P X :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- A family realizes the prescribed laws exactly when its coordinates are measurable and have
those laws, the family is independent, and the underlying measure is a probability measure. -/
theorem IndependentRealLawFamily.iff_spec {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {μ : Fin n → Measure ℝ} {P : Measure Ω} {X : Fin n → Ω → ℝ} :
    IndependentRealLawFamily n μ P X ↔
      (∀ i, Measurable (X i)) ∧ (∀ i, HasLaw (X i) (μ i) P) ∧
        iIndepFun X P ∧ IsProbabilityMeasure P :=
  ⟨fun h => ⟨h.measurable, h.hasLaw, h.indep, h.isProbabilityMeasure⟩,
    fun h => IndependentRealLawFamily.ofSpec h⟩

/-- Any finite family of probability measures on `ℝ` can be realized as the laws of an independent
family of measurable real-valued random variables on a common probability space. -/
theorem exists_independent_real_law_family
    (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ X : Fin n → Ω → ℝ,
      IndependentRealLawFamily n μ P X := by
  obtain ⟨Ω, mΩ, P, X, hMeasurable, hHasLaw, hIndep, hProb⟩ :=
    ProbabilityTheory.exists_hasLaw_indepFun (fun _ : Fin n => ℝ) μ
  exact ⟨Ω, mΩ, P, X, ⟨hMeasurable, hHasLaw, hIndep, hProb⟩⟩

end ProbabilityTheory
