/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.LargeDeviations.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Uniqueness of large deviations rate functions

A family of probability measures on a pseudometric space has at most one
lower semicontinuous rate for a given large deviations principle. The proof
compares the lower bound on an open ball with the upper bound on a containing
closed ball. The result applies along a nontrivial filter and specializes
to the positive-scale limit at zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open Filter MeasureTheory

namespace ProbabilityTheory

/-- A strict cutoff below a lower semicontinuous function at `x` remains strict on some
closed ball of positive radius about `x`. -/
private theorem exists_closedBallSubsetSuperlevel_of_lowerSemicontinuous
    {E : Type*} [PseudoMetricSpace E] {J : E → ENNReal}
    (hJ : LowerSemicontinuous J) {x : E} {r : NNReal}
    (hr : (r : ENNReal) < J x) :
    ∃ δ > 0, Metric.closedBall x δ ⊆ {y | (r : ENNReal) < J y} := by
  have hOpen : IsOpen (J ⁻¹' Set.Ioi (r : ENNReal)) := hJ.isOpen_preimage (r : ENNReal)
  have hx : x ∈ J ⁻¹' Set.Ioi (r : ENNReal) := hr
  rcases Metric.mem_nhds_iff.mp (hOpen.mem_nhds hx) with ⟨δ, hδpos, hδsubset⟩
  refine ⟨δ / 2, half_pos hδpos, ?_⟩
  intro y hy
  exact hδsubset (Metric.closedBall_subset_ball (half_lt_self hδpos) hy)

variable {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
variable {ι : Type*} {μ : ι → ProbabilityMeasure E} {ε : ι → PositiveParameter}
  {l : Filter ι} [l.NeBot] {I J : E → ENNReal}

/-- Every finite strict cutoff below `J x` is at most `I x` when both rates satisfy the large
deviations principle for the same probability family, positive scale, and nontrivial filter. -/
private theorem nnrealCutoff_le_leftRate_of_sameLdp
    (hI : HasLargeDeviationsPrincipleAlong μ ε l I)
    (hJ : HasLargeDeviationsPrincipleAlong μ ε l J) {x : E} {r : NNReal}
    (hr : (r : ENNReal) < J x) :
    (r : ENNReal) ≤ I x := by
  rcases exists_closedBallSubsetSuperlevel_of_lowerSemicontinuous hJ.lowerSemicontinuous hr with
    ⟨δ, hδpos, hδsubset⟩
  have hLower :
      -sInf ((fun y ↦ (I y : EReal)) '' Metric.ball x δ) ≤
        liminf (scaledLogMassAlong (fun i ↦ (μ i : Measure E)) ε (Metric.ball x δ)) l :=
    hI.open_lower_bound Metric.isOpen_ball
  have hUpper :
      limsup (scaledLogMassAlong (fun i ↦ (μ i : Measure E)) ε (Metric.closedBall x δ)) l ≤
        -sInf ((fun y ↦ (J y : EReal)) '' Metric.closedBall x δ) :=
    hJ.closed_upper_bound Metric.isClosed_closedBall
  have hMono :
      liminf (scaledLogMassAlong (fun i ↦ (μ i : Measure E)) ε (Metric.ball x δ)) l ≤
        limsup (scaledLogMassAlong (fun i ↦ (μ i : Measure E)) ε (Metric.closedBall x δ)) l := by
    -- Pointwise domination on the nested balls gives the comparison of limits.
    refine Filter.liminf_le_limsup_of_frequently_le (Filter.Frequently.of_forall ?_)
    exact fun i ↦ scaledLogMassAlong_mono (fun i ↦ (μ i : Measure E)) ε
      Metric.ball_subset_closedBall i
  have hsInfJ_le_hsInfI :
      sInf ((fun y ↦ (J y : EReal)) '' Metric.closedBall x δ) ≤
        sInf ((fun y ↦ (I y : EReal)) '' Metric.ball x δ) :=
    EReal.neg_le_neg_iff.mp (hLower.trans (hMono.trans hUpper))
  have hr_le_sInfJ :
      ((r : ENNReal) : EReal) ≤ sInf ((fun y ↦ (J y : EReal)) '' Metric.closedBall x δ) := by
    -- Every point of the chosen closed ball stays above the cutoff.
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_of_lt (hδsubset hy))
  have hsInfI_le_Ix :
      sInf ((fun y ↦ (I y : EReal)) '' Metric.ball x δ) ≤ (I x : EReal) :=
    sInf_le ⟨x, Metric.mem_ball_self hδpos, rfl⟩
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp
    (hr_le_sInfJ.trans (hsInfJ_le_hsInfI.trans hsInfI_le_Ix))

/-- The open-set lower bound for `I` and the closed-set upper bound for `J`, together with lower
semicontinuity of `J`, imply `J x ≤ I x` for every `x` under the same large deviations principle. -/
private theorem rateFunction_le_of_sameLdp
    (hI : HasLargeDeviationsPrincipleAlong μ ε l I)
    (hJ : HasLargeDeviationsPrincipleAlong μ ε l J) :
    ∀ x, J x ≤ I x := by
  intro x
  -- Finite strict cutoffs determine the order even when the rate is infinite.
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  exact nnrealCutoff_le_leftRate_of_sameLdp hI hJ (x := x) hr

/-- A probability measure family on a pseudometric space has a unique large deviations rate
function for a fixed positive scale and nontrivial filter. -/
theorem HasLargeDeviationsPrincipleAlong.rateFunction_unique
    (hI : HasLargeDeviationsPrincipleAlong μ ε l I)
    (hJ : HasLargeDeviationsPrincipleAlong μ ε l J) :
    I = J := by
  funext x
  exact le_antisymm (rateFunction_le_of_sameLdp hJ hI x) (rateFunction_le_of_sameLdp hI hJ x)

/-- If the same positive-parameter probability measure family satisfies the large deviations
principle as the parameter tends to zero from the right with rates `I` and `J`, they coincide. -/
theorem HasLargeDeviationsPrinciple.rateFunction_unique
    (μ : PositiveProbabilityFamily E) {I J : E → ENNReal}
    (hI : HasLargeDeviationsPrinciple μ I) (hJ : HasLargeDeviationsPrinciple μ J) :
    I = J :=
  HasLargeDeviationsPrincipleAlong.rateFunction_unique hI hJ

end ProbabilityTheory
