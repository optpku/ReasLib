/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Dynamics.BirkhoffSum.Measurable
public import ReasLib.Dynamics.Ergodic.InvariantEvent

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Order.Filter.AtTopBot.Group

/-!
# Divergence of Birkhoff sums

For a measurable self-map and a measurable real observable, the set of
starting points whose Birkhoff sums tend to positive infinity is a measurable
invariant event. For an ergodic probability measure, this divergence occurs
almost surely exactly when the event has positive probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Filter MeasureTheory
open scoped MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

-- Proof sketch: combine `measurableSet_tendsto` with the shift-invariance proof coming from
-- `birkhoffSum_succ'`.
/-- For a measurable self-map and a measurable real observable, the event that the Birkhoff
sums tend to `+∞` is measurable and equals its preimage under the map. -/
theorem MeasureTheory.isInvariantEvent_birkhoffSum_tendsto_atTop {τ : Ω → Ω} (hτ : Measurable τ)
    {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) :
    IsInvariantEvent τ {ω | Tendsto (fun n ↦ birkhoffSum τ X₀ n ω) atTop atTop} := by
  change MeasurableSet {ω | Tendsto (fun n ↦ birkhoffSum τ X₀ n ω) atTop atTop} ∧
      τ ⁻¹' {ω | Tendsto (fun n ↦ birkhoffSum τ X₀ n ω) atTop atTop}
        = {ω | Tendsto (fun n ↦ birkhoffSum τ X₀ n ω) atTop atTop}
  refine ⟨measurableSet_tendsto (l := (atTop : Filter ℕ)) (atTop : Filter ℝ)
    (measurable_birkhoffSum hτ hX₀), ?_⟩
  ext ω
  constructor
  · intro h
    change Tendsto (fun n ↦ birkhoffSum τ X₀ n (τ ω)) atTop atTop at h
    have hEq : (fun n ↦ birkhoffSum τ X₀ (n + 1) ω)
        = fun n ↦ X₀ ω + birkhoffSum τ X₀ n (τ ω) := by
      funext n
      exact birkhoffSum_succ_apply' τ X₀ n ω
    have hshift : Tendsto (fun n ↦ birkhoffSum τ X₀ (n + 1) ω) atTop atTop := by
      rw [hEq]
      simpa using tendsto_atTop_add_const_left atTop (X₀ ω) h
    exact (tendsto_add_atTop_iff_nat 1).1 hshift
  · intro h
    have hshift : Tendsto (fun n ↦ birkhoffSum τ X₀ (n + 1) ω) atTop atTop :=
      (tendsto_add_atTop_iff_nat 1).2 h
    have hEq : (fun n ↦ birkhoffSum τ X₀ (n + 1) ω)
        = fun n ↦ X₀ ω + birkhoffSum τ X₀ n (τ ω) := by
      funext n
      exact birkhoffSum_succ_apply' τ X₀ n ω
    rw [hEq] at hshift
    have h' := tendsto_atTop_add_const_left atTop (-X₀ ω) hshift
    simpa [add_assoc] using h'

-- Proof sketch: combine the ergodic invariant-event criterion with the measurability and
-- invariance of the Birkhoff-sum divergence event.
/-- For an ergodic self-map on a probability space and a measurable real observable, the
Birkhoff sums tend to `+∞` almost surely if and only if that event has positive probability.
The observable needs no integrability hypothesis. -/
theorem orbit_partial_sum_tendsto_atTop_ae_iff_measure_pos_of_ergodic
    (P : Measure Ω) [IsProbabilityMeasure P] {τ : Ω → Ω}
    (hτ : Ergodic τ P) {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ birkhoffSum τ X₀ n ω) atTop atTop) ↔
      0 < P {ω | Tendsto (fun n ↦ birkhoffSum τ X₀ n ω) atTop atTop} := by
  simpa using Ergodic.ae_mem_iff_measure_pos P hτ
    (MeasureTheory.isInvariantEvent_birkhoffSum_tendsto_atTop hτ.measurable hX₀)
