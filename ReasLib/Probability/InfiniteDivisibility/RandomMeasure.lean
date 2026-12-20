/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomMeasure
public import ReasLib.Probability.Independence.IID
public import ReasLib.Probability.InfiniteDivisibility
public import ReasLib.Probability.Convolution.IndependentSum
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Infinite divisibility of random measures

An infinitely divisible random measure can be written, for each positive integer
`n`, as a sum of `n` independent identically distributed random measures on
the same probability space. The case `n = 1` gives measurability and almost-sure
local finiteness. The law of a summand is an additive convolution root of the law
of the original measure-valued map.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 24.
-/

public section

open MeasureTheory
open scoped BigOperators MeasureTheory

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E] [TopologicalSpace E]

/-- A measure-valued function `X` is infinitely divisible under `P` if, for every positive
integer `n`, it is the sum of `n` i.i.d. random measures on the same probability space. -/
@[expose]
def IsInfinitelyDivisibleRandomMeasure
    (P : ProbabilityMeasure Ω) (X : Ω → Measure E) : Prop :=
  ∀ n : ℕ+, ∃ Y : Fin n → Ω → Measure E,
    (∀ i, IsRandomMeasure P (Y i)) ∧
    IsIID Y (P : Measure Ω) ∧
    X = ∑ i, Y i

/-- The decomposition of an infinitely divisible random measure at `n = 1` shows that it is
measurable and almost surely locally finite. -/
theorem IsInfinitelyDivisibleRandomMeasure.isRandomMeasure
    {P : ProbabilityMeasure Ω} {X : Ω → Measure E}
    (hX : IsInfinitelyDivisibleRandomMeasure P X) :
    IsRandomMeasure P X := by
  rcases hX 1 with ⟨Y, hYrm, _, hsum⟩
  have hsingle : X = Y (0 : Fin 1) :=
    hsum.trans (Fin.sum_univ_one Y)
  rw [hsingle]
  exact hYrm (0 : Fin 1)

/-- The pushforward law of an infinitely divisible random measure admits an additive convolution
root of every positive order on the measurable space `Measure E`. -/
theorem IsInfinitelyDivisibleRandomMeasure.law_isInfinitelyDivisible
    {P : ProbabilityMeasure Ω} {X : Ω → Measure E}
    (hX : IsInfinitelyDivisibleRandomMeasure P X) :
    MeasureTheory.ProbabilityMeasure.IsInfinitelyDivisible
      (ProbabilityMeasure.mapAEMeasurable P hX.isRandomMeasure.measurable.aemeasurable) where
  exists_root n := by
    rcases hX n with ⟨Y, hYrm, hYiid, hsum⟩
    let ν := ProbabilityMeasure.mapAEMeasurable P (hYrm 0).measurable.aemeasurable
    have hLaw0 : HasLaw (Y 0) (ν : Measure (Measure E)) P :=
      ⟨(hYrm 0).measurable.aemeasurable, rfl⟩
    have hLaw : ∀ i, HasLaw (Y i) (ν : Measure (Measure E)) P :=
      fun i ↦ (hYiid.identDistrib 0 i).hasLaw hLaw0
    have hSumLaw :
        HasLaw (fun ω ↦ ∑ i, Y i ω)
          ((ν ^ (n : ℕ) : ProbabilityMeasure (Measure E)) : Measure (Measure E)) P := by
      simpa using hasLaw_finsetSum_pow P ν Y (fun i ↦ (hYrm i).measurable)
        hLaw hYiid.iIndepFun Finset.univ
    have hsum_pointwise : X = fun ω ↦ ∑ i, Y i ω := by
      funext ω
      simpa only [Finset.sum_apply] using congrFun hsum ω
    refine ⟨ν, ProbabilityMeasure.toMeasure_injective ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, hsum_pointwise]
    exact hSumLaw.map_eq.symm

end ProbabilityTheory
