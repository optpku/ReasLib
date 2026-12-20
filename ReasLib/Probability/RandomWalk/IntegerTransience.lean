/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.IntegerEnvironment
public import ReasLib.Probability.Process.Markov.Recurrence

import ReasLib.Probability.RandomWalk.Solomon
import ReasLib.Probability.Process.Markov.IrreducibleRecurrence
import Mathlib.Tactic.Linarith

/-!
# Transience of right-biased walks on the integers

A realized nearest-neighbor walk on the integers with right-jump probability
greater than one half is transient at every state. For a bias strictly between
one half and one, the proof uses the recurrence criterion for an elliptic
environment and the convergence of a geometric series. At bias one every
step moves right, so the walk never returns at positive times.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory unitInterval

noncomputable section

universe u

namespace ProbabilityTheory.IntegerWalk

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A walk with bias one never returns at positive times, so every state is transient. -/
theorem allStatesTransient_of_bias_one
    (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ Kernel.translate (stepPMF (1 : I)).toMeasure ^ n)
      P X] :
    ∀ x : ℤ, IsTransientState P X x := by
  intro x
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ Kernel.translate (stepPMF (1 : I)).toMeasure ^ n)
        P X := inferInstance
  have hhit_zero :
      (P x : Measure Ω) {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} = 0 := by
    have hnull :
        ∀ n : ℕ, (P x : Measure Ω) {ω | 0 < n ∧ X n ω = x} = 0 := by
      intro n
      by_cases hn : 0 < n
      · have hset : {ω | 0 < n ∧ X n ω = x} = {ω | X n ω = x} := by
          ext ω
          simp [hn]
        have hpreimage : {ω | X n ω = x} = X n ⁻¹' ({x} : Set ℤ) := by
          ext ω
          simp
        rw [hset]
        rw [hpreimage]
        rw [← Measure.map_apply (hReal.measurable_process n) (measurableSet_singleton x)]
        rw [hReal.transition_eq x n, stepKernel_one_pow_apply]
        have hneq : x ≠ x + n := by
          omega
        simp [hneq]
      · have hset : {ω | 0 < n ∧ X n ω = x} = (∅ : Set Ω) := by
          ext ω
          simp [hn]
        rw [hset]
        simp
    have hUnion :
        {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} = ⋃ n : ℕ, {ω | 0 < n ∧ X n ω = x} := by
      ext ω
      simp
    rw [hUnion]
    exact measure_iUnion_null hnull
  -- Proof comment: the positive-time return event has measure `0`, so the return probability is
  -- `0 < 1` and the state is transient.
  rw [IsTransientState, everHitsProbability_def]
  simp [Measure.real, hhit_zero]

/-- A realized nearest-neighbor walk on the integers with right-jump probability
`p > 1 / 2` is not recurrent. -/
theorem not_recurrent_of_half_lt
    (p : I) (hp : 1 / 2 < (p : ℝ))
    (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ Kernel.translate (stepPMF p).toMeasure ^ n)
      P X] :
    ¬ IsRecurrentMarkovChain P X := by
  by_cases hp_eq_one : (p : ℝ) = 1
  · intro hrec
    have hp_eq : p = (1 : I) := Subtype.ext hp_eq_one
    subst hp_eq
    have htrans := allStatesTransient_of_bias_one P X
    have hnot_transient0 : ¬ IsTransientState P X 0 := by
      rw [IsTransientState, hrec 0]
      simp
    exact hnot_transient0 (htrans 0)
  have hp0 : 0 < (p : ℝ) := by
    linarith
  have hp1 : (p : ℝ) < 1 := by
    exact lt_of_le_of_ne p.2.2 hp_eq_one
  let W : RandomEnvironment := environment p
  have hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X :=
    environment_realization p P X
  have hW : W.IsElliptic := by
    exact environment_isElliptic p hp0 hp1
  have hRplus_lt_top : R⁺[W] < ∞ := by
    simpa [W] using environment_rightSeries_lt_top p hp
  intro hrec
  have hrec0 : IsRecurrentState P X 0 := hrec 0
  have hres_top :
      effectiveResistanceToInfinity (randomEnvironmentConductance W) P X 0 = ∞ := by
    exact
      (@randomEnvironment_recurrent_zero_iff_resistance_top Ω _ W P X hReal hW).1 hrec0
  have hparallel_lt_top :
      ((R⁻[W])⁻¹ + (R⁺[W])⁻¹)⁻¹ < ∞ := by
    have hsum_pos : 0 < (R⁻[W])⁻¹ + (R⁺[W])⁻¹ := by
      exact lt_of_lt_of_le ((ENNReal.inv_pos).2 hRplus_lt_top.ne)
        (le_add_of_nonneg_left zero_le)
    rw [lt_top_iff_ne_top]
    exact (ENNReal.inv_ne_top).2 (ne_of_gt hsum_pos)
  have hres_lt_top :
      effectiveResistanceToInfinity (randomEnvironmentConductance W) P X 0 < ∞ := by
    rw [@randomEnvironment_effectiveResistanceToInfinity_eq_parallel Ω _ W P X hReal hW]
    exact hparallel_lt_top
  exact (ne_of_lt hres_lt_top) hres_top

/-- If the right-jump probability satisfies `p > 1 / 2`, every integer state of a
realized nearest-neighbor walk is transient. -/
theorem allStatesTransient_of_half_lt
    (p : I) (hp : 1 / 2 < (p : ℝ))
    (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ Kernel.translate (stepPMF p).toMeasure ^ n)
      P X] :
    ∀ x : ℤ, IsTransientState P X x := by
  by_cases hp_one : (p : ℝ) = 1
  · have hp_eq : p = (1 : I) := Subtype.ext hp_one
    subst hp_eq
    -- Proof comment: at the endpoint `p = 1`, the walk is the deterministic right shift.
    exact allStatesTransient_of_bias_one P X
  · have hp0 : 0 < (p : ℝ) := by
      linarith
    have hp1 : (p : ℝ) < 1 := by
      exact lt_of_le_of_ne p.2.2 hp_one
    have hnot_recurrent : ¬ IsRecurrentMarkovChain P X :=
      not_recurrent_of_half_lt p hp P X
    let matrix := fun x y ↦ Kernel.translate (stepPMF p).toMeasure x {y}
    have hkernel : discreteMatrixKernel matrix = Kernel.translate (stepPMF p).toMeasure :=
      discreteMatrixKernel_singletonMass _
    have hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel matrix ^ n) P X := by
      rw [hkernel]
      infer_instance
    exact (@recurrent_or_transient_of_matrixKernel_irreducible ℤ _ _ Ω _ matrix P X hReal
      (stepMatrixKernel_isIrreducible p hp0 hp1)).resolve_left hnot_recurrent

end ProbabilityTheory.IntegerWalk
