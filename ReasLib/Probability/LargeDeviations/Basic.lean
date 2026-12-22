/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Real.Positive
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Order.DenselyOrdered
import ReasLib.Analysis.Asymptotics.SmallNoiseExpGrowth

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

/-- A family of probability measures indexed by positive parameters. -/
abbrev PositiveProbabilityFamily (E : Type u) [MeasurableSpace E] :=
  PosReal → ProbabilityMeasure E

/-- The filter describing the regime `ε ↓ 0` on the positive parameter space. -/
def positiveParameterFilter : Filter PosReal :=
  Filter.comap ((↑) : PosReal → ℝ) (𝓝[>] (0 : ℝ))

/-- The filter of strictly positive real parameters tending to zero is nontrivial. -/
instance positiveParameterFilter_neBot : NeBot positiveParameterFilter := by
  rw [positiveParameterFilter]
  exact (show NeBot (𝓝[>] (0 : ℝ)) from inferInstance).comap_of_range_mem (by
    simpa only [PosReal, Subtype.range_coe] using
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)))

/-- Coercion to the reals sends the positive-parameter filter to the right-neighborhood
filter at zero. -/
theorem positiveParameterFilter_map_coe :
    Filter.map ((↑) : PosReal → ℝ) positiveParameterFilter = 𝓝[>] (0 : ℝ) := by
  rw [positiveParameterFilter]
  refine Filter.map_comap_of_mem ?_
  simpa only [PosReal, Subtype.range_coe] using
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))

open scoped ENNReal in
/-- The lower comparison term `ε log (1 / 2)` is eventually above any
strictly negative test value along the positive-parameter filter. -/
private theorem eventually_lt_scaledLogHalf {y : EReal} (hy : y < 0) :
    ∀ᶠ ε : PosReal in positiveParameterFilter,
      y < ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) := by
  have hbase :
      Tendsto (fun ε : ℝ ↦ (ε : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞))
        (𝓝[>] (0 : ℝ)) (nhds (0 : EReal)) :=
    ENNReal.tendsto_smallNoiseLogConst (b := (1 / 2 : ℝ≥0∞)) (by norm_num) (by simp)
  have hcoe :
      Tendsto ((↑) : PosReal → ℝ) positiveParameterFilter (𝓝[>] (0 : ℝ)) := by
    rw [positiveParameterFilter]
    exact Filter.map_comap_le
  have htendsto :
      Tendsto
        (fun ε : PosReal ↦ ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞))
        positiveParameterFilter (nhds (0 : EReal)) := by
    exact hbase.comp hcoe
  exact htendsto (Ioi_mem_nhds hy)

variable {E : Type u} [MeasurableSpace E]

/-- The scaled logarithmic mass `εᵢ log μᵢ(s)` associated with a reindexing `i ↦ εᵢ > 0`. -/
def scaledLogMassAlong {ι : Type v}
    (μ : ι → Measure E) (ε : ι → PosReal) (s : Set E) (i : ι) : EReal :=
  ((ε i : ℝ) : EReal) * ENNReal.log ((μ i) s)

/-- Unfolding `scaledLogMassAlong` gives the reindexed scaled logarithmic mass `εᵢ log μᵢ(s)`. -/
theorem scaledLogMassAlong_def {ι : Type v}
    (μ : ι → Measure E) (ε : ι → PosReal) (s : Set E) (i : ι) :
    scaledLogMassAlong μ ε s i = ((ε i : ℝ) : EReal) * ENNReal.log ((μ i) s) := rfl

/-- For a family of measures and positive scales, enlarging the set can only increase the
scaled logarithmic mass at each index. -/
theorem scaledLogMassAlong_mono {ι : Type v}
    (μ : ι → Measure E) (ε : ι → PosReal) {s t : Set E}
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
    (μ : ι → ProbabilityMeasure E) (ε : ι → PosReal)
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
def congrRate {ι : Type v} {μ : ι → ProbabilityMeasure E} {ε : ι → PosReal}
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

open scoped ENNReal in
/-- If a probability measure puts less than `1 / 2` mass on the
complement of a measurable set, then the set itself carries at least `1 / 2` mass. -/
private theorem one_half_le_measure_of_compl_lt_half
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : Set ℝ} (hs : MeasurableSet s)
    (hcompl : μ sᶜ < (1 / 2 : ℝ≥0∞)) :
    (1 / 2 : ℝ≥0∞) ≤ μ s := by
  refine le_of_not_gt fun h ↦ ?_
  have hlt := ENNReal.add_lt_add h hcompl
  rw [prob_add_prob_compl (μ := μ) hs, ENNReal.add_halves] at hlt
  exact lt_irrefl _ hlt

/-- A closed set in `ℝ` that misses `0` stays a positive distance
away from the origin. -/
private theorem exists_pos_le_abs_of_isClosed_of_zero_not_mem {F : Set ℝ} (hF : IsClosed F)
    (h0 : (0 : ℝ) ∉ F) :
    ∃ r > 0, ∀ x ∈ F, r ≤ |x| := by
  have hnhds : Fᶜ ∈ 𝓝 (0 : ℝ) := hF.isOpen_compl.mem_nhds h0
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨r, hr, ?_⟩
  intro x hx
  refine le_of_not_gt fun hxlt ↦ ?_
  have hxball : x ∈ Metric.ball (0 : ℝ) r := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hxlt
  exact (hrsub hxball) hx

end ProbabilityTheory
