/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Distribution.DivergencePairing.Basic

/-!
# Basic distributional total variation

The distributional total variation of an `L¹` function on an open Euclidean domain
is the extended-real supremum of its signed divergence pairings with admissible test fields.
The order laws characterize upper bounds and give equality when a field attains such a bound.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The distributional total variation of `f ∈ L¹(Ω)` is the extended-real
supremum of the signed integral divergence pairing
`∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω` over ambient `C¹`
vector fields `v` with compact support contained in `Ω` and `‖v x‖ ≤ 1`
for every `x ∈ Ω`. -/
@[expose]
def totalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) : EReal :=
  sSup (Set.range fun v : AdmissibleTestField Ω ↦
    (admissibleDivergencePairing f v : EReal))

/-- The total variation of `f ∈ L¹(Ω)` equals the extended-real supremum
of its admissible divergence pairings. -/
theorem totalVariation_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    totalVariation f =
      sSup (Set.range fun v : AdmissibleTestField Ω ↦
        (admissibleDivergencePairing f v : EReal)) := by
  -- Unfold the definition to expose the defining supremum.
  simp [totalVariation]

/-- Every admissible divergence pairing is bounded above by `totalVariation`. -/
theorem admissibleDivergencePairing_le_totalVariation
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    (admissibleDivergencePairing f v : EReal) ≤ totalVariation f := by
  rw [totalVariation_def]
  exact le_sSup ⟨v, rfl⟩

/-- An `EReal` upper bound for every admissible divergence pairing bounds
`totalVariation`. -/
theorem totalVariation_le_of_forall_admissibleDivergencePairing_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    {a : EReal}
    (ha : ∀ v : AdmissibleTestField Ω, (admissibleDivergencePairing f v : EReal) ≤ a) :
    totalVariation f ≤ a := by
  rw [totalVariation_def]
  refine sSup_le ?_
  rintro _ ⟨v, rfl⟩
  exact ha v

/-- A total-variation value is identified once every admissible divergence pairing is bounded
above by `a` and one admissible test field attains `a`. -/
theorem totalVariation_eq_of_pairing_upper_bound_and_attained
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    {a : EReal}
    (hupper :
      ∀ v : AdmissibleTestField Ω, (admissibleDivergencePairing f v : EReal) ≤ a)
    (v : AdmissibleTestField Ω)
    (hsharp : (admissibleDivergencePairing f v : EReal) = a) :
    totalVariation f = a := by
  apply le_antisymm
  · exact totalVariation_le_of_forall_admissibleDivergencePairing_le f hupper
  · rw [← hsharp]
    exact admissibleDivergencePairing_le_totalVariation f v

end VariationalRegularization
