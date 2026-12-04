/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Local domination for finite measures

If finite measures `μ` and `ν` are not mutually singular, there is a measurable
set of positive `μ`-measure on which `ν` dominates a positive multiple of `μ`.
The same constant works for every measurable subset of that set.
-/

public section

open scoped MeasureTheory

namespace MeasureTheory.Measure

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- If finite measures `μ` and `ν` are not mutually singular, there is a measurable set
`A` of positive `μ`-measure and a positive constant `ε : NNReal` such that
`ε * μ E ≤ ν E` for every measurable subset `E ⊆ A`. -/
theorem exists_mul_le_on_subsets_of_not_mutuallySingular
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ¬ μ ⟂ₘ ν) :
    ∃ A : Set Ω, MeasurableSet A ∧ 0 < μ A ∧
      ∃ ε : NNReal, 0 < ε ∧
        ∀ E : Set Ω, MeasurableSet E → E ⊆ A → ε * μ E ≤ ν E := by
  obtain ⟨ε, hε, A, hAmeas, hApos, hA⟩ :=
    exists_positive_of_not_mutuallySingular ν μ (fun hνμ => h hνμ.symm)
  refine ⟨A, hAmeas, hApos, ε, hε, ?_⟩
  intro E hEmeas hEA
  simpa [Set.inter_eq_left.mpr hEA] using hA E hEmeas

end MeasureTheory.Measure
