/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The large deviations principle along a filter

The large deviations principle for a probability family compares the scaled log
mass of an event with the negative infimum of a lower semicontinuous rate function
on that event. It imposes a lower limit bound on open sets and an upper limit bound
on closed sets.

The general definition allows an arbitrary index filter and positive scales. The
specialization to a positive real parameter `ε` tending to zero uses
`ε log (μ ε s)` as the scaled log mass.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

noncomputable section

universe u v

namespace ProbabilityTheory

/-- The parameter space of strictly positive real numbers `ε > 0`. -/
abbrev PositiveParameter := Set.Ioi (0 : ℝ)

/-- A family of probability measures indexed by positive parameters. -/
abbrev PositiveProbabilityFamily (E : Type u) [MeasurableSpace E] :=
  PositiveParameter → ProbabilityMeasure E

/-- The filter describing the regime `ε ↓ 0` on the positive parameter space. -/
def positiveParameterFilter : Filter PositiveParameter :=
  Filter.comap ((↑) : PositiveParameter → ℝ) (𝓝[>] (0 : ℝ))

/-- The filter of strictly positive real parameters tending to zero is nontrivial. -/
instance positiveParameterFilter_neBot : NeBot positiveParameterFilter := by
  rw [positiveParameterFilter]
  exact (show NeBot (𝓝[>] (0 : ℝ)) from inferInstance).comap_of_range_mem (by
    simpa only [PositiveParameter, Subtype.range_coe] using
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)))

/-- Coercion to the reals sends the positive-parameter filter to the right-neighborhood
filter at zero. -/
theorem positiveParameterFilter_map_coe :
    Filter.map ((↑) : PositiveParameter → ℝ) positiveParameterFilter = 𝓝[>] (0 : ℝ) := by
  rw [positiveParameterFilter]
  refine Filter.map_comap_of_mem ?_
  simpa only [PositiveParameter, Subtype.range_coe] using
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))

variable {E : Type u} [MeasurableSpace E]

/-- The scaled logarithmic mass `εᵢ log μᵢ(s)` associated with a reindexing `i ↦ εᵢ > 0`. -/
def scaledLogMassAlong {ι : Type v}
    (μ : ι → Measure E) (ε : ι → PositiveParameter) (s : Set E) (i : ι) : EReal :=
  ((ε i : ℝ) : EReal) * ENNReal.log ((μ i) s)

/-- Unfolding `scaledLogMassAlong` gives the reindexed scaled logarithmic mass `εᵢ log μᵢ(s)`. -/
theorem scaledLogMassAlong_def {ι : Type v}
    (μ : ι → Measure E) (ε : ι → PositiveParameter) (s : Set E) (i : ι) :
    scaledLogMassAlong μ ε s i = ((ε i : ℝ) : EReal) * ENNReal.log ((μ i) s) := rfl

/-- For a family of measures and positive scales, enlarging the set can only increase the
scaled logarithmic mass at each index. -/
theorem scaledLogMassAlong_mono {ι : Type v}
    (μ : ι → Measure E) (ε : ι → PositiveParameter) {s t : Set E}
    (hst : s ⊆ t) (i : ι) :
    scaledLogMassAlong μ ε s i ≤ scaledLogMassAlong μ ε t i := by
  rw [scaledLogMassAlong_def, scaledLogMassAlong_def]
  have hε : (0 : EReal) ≤ ((ε i : ℝ) : EReal) := EReal.coe_nonneg.mpr (le_of_lt (ε i).2)
  exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log (measure_mono hst)) hε

variable [TopologicalSpace E]

/-- A family of probability measures indexed by `ι`,
with positive speed parameters `ε i`, satisfies the large deviations principle along the ambient
filter `l` with rate function `I` if `I` is lower semicontinuous, the logarithmic
liminf bound holds on every open set, and the logarithmic limsup bound holds on every closed set. -/
structure HasLargeDeviationsPrincipleAlong {ι : Type v}
    (μ : ι → ProbabilityMeasure E) (ε : ι → PositiveParameter)
    (l : Filter ι) (I : E → ENNReal) : Prop where
  /-- The candidate rate function is lower semicontinuous. -/
  lowerSemicontinuous : LowerSemicontinuous I
  /-- The logarithmic lower bound holds on every open set. -/
  open_lower_bound :
    ∀ ⦃U : Set E⦄, IsOpen U →
      -sInf ((fun x ↦ (I x : EReal)) '' U) ≤
        liminf (scaledLogMassAlong (fun i ↦ (μ i : Measure E)) ε U) l
  /-- The logarithmic upper bound holds on every closed set. -/
  closed_upper_bound :
    ∀ ⦃C : Set E⦄, IsClosed C →
      limsup (scaledLogMassAlong (fun i ↦ (μ i : Measure E)) ε C) l ≤
        -sInf ((fun x ↦ (I x : EReal)) '' C)

namespace HasLargeDeviationsPrincipleAlong

set_option linter.defProp false in
/-- Pointwise equal rate functions satisfy the same large deviations principle for a fixed
probability measure family, positive scale, and filter. -/
def congrRate {ι : Type v} {μ : ι → ProbabilityMeasure E} {ε : ι → PositiveParameter}
    {l : Filter ι} {I J : E → ENNReal} (h : HasLargeDeviationsPrincipleAlong μ ε l I)
    (hRate : ∀ x, I x = J x) : HasLargeDeviationsPrincipleAlong μ ε l J := by
  have hIJ : I = J := funext hRate
  cases hIJ
  exact h

end HasLargeDeviationsPrincipleAlong

/-- The large deviations principle as `ε ↓ 0` for a family of probability measures indexed by
positive reals uses the index itself as the scale and the filter `positiveParameterFilter`. -/
abbrev HasLargeDeviationsPrinciple
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) : Prop :=
  HasLargeDeviationsPrincipleAlong μ id positiveParameterFilter I

end ProbabilityTheory
