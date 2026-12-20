/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Regular and Radon measures

Regular and Radon measures are both defined to be σ-finite and inner regular.
The regular predicate also requires outer regularity, and the Radon predicate
requires local finiteness. Finite Borel measures on Polish spaces satisfy both
predicates.

The module relates Radon measures to finiteness on compact sets under local
finiteness and shows that inner regular Borel measures are determined by their
values on compact sets.
-/

@[expose] public section

universe u

open MeasureTheory Measure

variable {α : Type u} [TopologicalSpace α] [MeasurableSpace α]
variable {μ : Measure α}

/-- A regular measure is σ-finite, inner regular, and outer regular. -/
def IsRegularMeasure (μ : Measure α) : Prop :=
  SigmaFinite μ ∧ InnerRegular μ ∧ OuterRegular μ

/-- A Radon measure is σ-finite, inner regular, and locally finite. -/
def IsRadonMeasure (μ : Measure α) : Prop :=
  SigmaFinite μ ∧ InnerRegular μ ∧ IsLocallyFiniteMeasure μ

namespace IsRegularMeasure

/-- A σ-finite, inner regular, outer regular measure is regular. -/
theorem of_owner (μ : Measure α) [SigmaFinite μ] [InnerRegular μ] [OuterRegular μ] :
    IsRegularMeasure μ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Every regular measure is σ-finite. -/
theorem sigmaFinite (hμ : IsRegularMeasure μ) : SigmaFinite μ := by
  rcases hμ with ⟨hσ, -, -⟩
  exact hσ

/-- Every regular measure is inner regular. -/
theorem innerRegular (hμ : IsRegularMeasure μ) : InnerRegular μ := by
  rcases hμ with ⟨-, hinner, -⟩
  exact hinner

/-- Every regular measure is outer regular. -/
theorem outerRegular (hμ : IsRegularMeasure μ) : OuterRegular μ := by
  rcases hμ with ⟨-, -, houter⟩
  exact houter

/-- Every finite Borel measure on a Polish space is regular. Finiteness gives σ-finiteness,
and the Polish topology gives compact inner regularity and outer regularity. -/
theorem of_isFiniteMeasure_of_polishSpace [BorelSpace α] [PolishSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] : IsRegularMeasure μ :=
  of_owner μ

end IsRegularMeasure

namespace IsRadonMeasure

/-- A σ-finite, inner regular, locally finite measure is Radon. -/
theorem of_owner (μ : Measure α) [SigmaFinite μ] [InnerRegular μ]
    [IsLocallyFiniteMeasure μ] :
    IsRadonMeasure μ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Every Radon measure is σ-finite. -/
theorem sigmaFinite (hμ : IsRadonMeasure μ) : SigmaFinite μ := by
  rcases hμ with ⟨hσ, -, -⟩
  exact hσ

/-- Every Radon measure is inner regular. -/
theorem innerRegular (hμ : IsRadonMeasure μ) : InnerRegular μ := by
  rcases hμ with ⟨-, hinner, -⟩
  exact hinner

/-- Every Radon measure is locally finite. -/
theorem locallyFinite (hμ : IsRadonMeasure μ) : IsLocallyFiniteMeasure μ := by
  rcases hμ with ⟨-, -, hloc⟩
  exact hloc

/-- On a σ-compact pseudometrizable Borel space, a locally finite measure is Radon if and
only if it is finite on compact sets. -/
theorem iff_isFiniteMeasureOnCompacts [BorelSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [SigmaCompactSpace α] (μ : Measure α) (hμloc : IsLocallyFiniteMeasure μ) :
    IsRadonMeasure μ ↔ IsFiniteMeasureOnCompacts μ := by
  constructor
  · intro hμ
    exact @isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure α _ _ μ hμ.locallyFinite
  · intro _
    have hσ : SigmaFinite μ := (@Measure.finiteSpanningSetsInCompact α _ _ _ μ hμloc).sigmaFinite
    -- Mathlib's inner regularity instance takes σ-finiteness as an instance argument.
    have innerRegularOfSigmaFinite : ∀ [SigmaFinite μ], InnerRegular μ :=
      fun [SigmaFinite μ] => inferInstance
    exact ⟨hσ, @innerRegularOfSigmaFinite hσ, hμloc⟩

/-- Every finite Borel measure on a Polish space is Radon. Finiteness gives σ-finiteness
and local finiteness, and the Polish topology gives compact inner regularity. -/
theorem of_isFiniteMeasure_of_polishSpace [BorelSpace α] [PolishSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] : IsRadonMeasure μ :=
  of_owner μ

end IsRadonMeasure

namespace MeasureTheory.FiniteMeasure

/-- On a Polish space equipped with its Borel σ-algebra, the underlying measure of each
bundled finite measure is Radon. -/
theorem isRadonMeasure_of_polish [BorelSpace α] [PolishSpace α]
    (μ : FiniteMeasure α) : IsRadonMeasure (μ : Measure α) :=
  IsRadonMeasure.of_isFiniteMeasure_of_polishSpace (μ : Measure α)

/-- Every finite measure on a locally compact separable metric space with its Borel
σ-algebra is Radon. -/
theorem isRadonMeasure {E : Type u} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : FiniteMeasure E) : IsRadonMeasure (μ : Measure E) :=
  IsRadonMeasure.of_owner (μ : Measure E)

section

variable {E : Type u} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
  [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- View a finite measure on a locally compact separable metric Borel space as a Radon measure. -/
def toRadonMeasure (μ : FiniteMeasure E) : {ν : Measure E // IsRadonMeasure ν} :=
  ⟨μ, μ.isRadonMeasure⟩

/-- Passage from a finite measure to a Radon measure preserves the underlying measure. -/
@[simp] theorem toRadonMeasure_coe (μ : FiniteMeasure E) :
    (μ.toRadonMeasure : Measure E) = (μ : Measure E) :=
  rfl

end

end MeasureTheory.FiniteMeasure

namespace MeasureTheory.Measure

/-- Two inner regular Borel measures are equal if they agree on every compact set. -/
theorem ext_of_isCompact [BorelSpace α] {μ ν : Measure α} [InnerRegular μ] [InnerRegular ν]
    (hK : ∀ ⦃K : Set α⦄, IsCompact K → μ K = ν K) : μ = ν := by
  ext A hA
  exact (InnerRegular.innerRegular (μ := μ)).eq_of_innerRegularWRT_of_forall_eq
    (InnerRegular.innerRegular (μ := ν)) (fun _ hKc ↦ hK hKc) hA

end MeasureTheory.Measure
