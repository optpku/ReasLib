/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.Recurrence
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.Composition.MeasureComp
public import ReasLib.Probability.Kernel.InvariantDistributions
public import ReasLib.Probability.Process.Markov.Irreducibility

/-!
# Return-cycle occupation measures

The occupation measure of a return cycle assigns each state the
expected number of visits from time zero up to the first positive
return to the starting state, excluding that return. For a recurrent
state the measure is invariant, and its total mass is the expected
return time. Positive recurrence therefore gives an invariant
probability by normalization, with mass at the starting state equal
to the reciprocal of the expected return time.

The module also proves uniqueness up to scaling for invariant measures
under irreducibility and recurrence, and rules out invariant
probabilities for irreducible transient chains.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- The occupation mass of the state `y` during the excursion from `x` up to the first positive
return to `x`, written as the sum of the probabilities of the events
`{ω | X n ω = y ∧ n < τ_x^1(ω)}`. This is the expected visit count
`𝔼_x [∑_{n=0}^{τ_x^1 - 1} 1_{ {X_n = y} }]`. -/
@[expose]
def returnCycleOccupationMass
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x y : E) : ℝ≥0∞ :=
  ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}

/-- The measure on the discrete state space whose singleton masses are the excursion occupation
mass before the first positive return to `x`. -/
@[expose]
def returnCycleOccupationMeasure
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x : E) : Measure E :=
  Measure.count.withDensity (returnCycleOccupationMass P X x)

-- Proof sketch: unfold `returnCycleOccupationMeasure`, evaluate the `withDensity` of
-- `Measure.count` on the singleton `{y}`, and use `Measure.count_singleton` to identify the value
-- with the density at `y`, which is `returnCycleOccupationMass P X x y`.
/-- The singleton mass formula for the return-cycle occupation
measure `returnCycleOccupationMeasure P X x`. -/
theorem returnCycleOccupationMeasure_apply_singleton
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x y : E) :
    (returnCycleOccupationMeasure P X x) {y} = returnCycleOccupationMass P X x y := by
  -- Proof comment: evaluate the weighted counting measure on the singleton `{y}` and identify the
  -- resulting count integral with the density value at `y`.
  simp [returnCycleOccupationMeasure, withDensity_apply]

section

variable {κ : ℕ → Kernel E E}
variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [IsMarkovProcessRealization κ P X]
variable [Countable E]

omit [Countable E] in
/-- The bounded first-return event is measurable with respect to the
time-`n` generated filtration. -/
private lemma measurableSet_firstReturnTimeLeInFiltration
    (x : E) (n : ℕ) :
    MeasurableSet[generatedFiltrationSpace X n] {ω | iteratedEntranceTime X x 1 ω ≤ n} := by
  -- Proof comment: rewrite the bounded event as a finite union of singleton fibers of the
  -- coordinates `X j` for `j ≤ n`, each of which already belongs to the time-`n` history
  -- sigma-algebra.
  have hEq :
      {ω | iteratedEntranceTime X x 1 ω ≤ n} =
        ⋃ j ∈ ((Finset.Icc 1 n : Finset ℕ) : Set ℕ), X j ⁻¹' ({x} : Set E) := by
    ext ω
    simp [firstReturnTime_le_iff]
  rw [hEq]
  refine MeasurableSet.biUnion (Set.to_countable _) ?_
  intro j hj
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hle : MeasurableSpace.comap (X j) ‹MeasurableSpace E› ≤ generatedFiltrationSpace X n := by
    exact le_iSup₂_of_le j hjn le_rfl
  have hmeas : Measurable[generatedFiltrationSpace X n] (X j) :=
    Measurable.of_comap_le hle
  exact hmeas (measurableSet_singleton x)

omit [Countable E] in
/-- The before-return tail event `{ω | n < τ_[X, x]^1(ω)}` is already
measurable at time `n`. -/
private lemma measurableSet_firstReturnTimeTailInFiltration
    (x : E) (n : ℕ) :
    MeasurableSet[generatedFiltrationSpace X n] {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  -- Proof comment: `n < τ_x^1` is the complement of the bounded-horizon return event
  -- `τ_x^1 ≤ n`, so filtration measurability follows from the previous lemma.
  have hEq :
      {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} = {ω | iteratedEntranceTime X x 1 ω ≤ n}ᶜ := by
    ext ω
    simp
  rw [hEq]
  exact (measurableSet_firstReturnTimeLeInFiltration x n).compl

/-- The deterministic-time Markov factorization is most stable in
real-valued form before transporting back to `ℝ≥0∞`, and it works for any measurable one-step
target set. -/
private lemma measure_inter_beforeReturn_step_mem_eq_mulReal
    (x y : E) {s : Set E} (hs : MeasurableSet s) (n : ℕ) :
    (P x : Measure Ω).real {ω |
        X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s} =
      ((κ 1) y s).toReal *
        (P x : Measure Ω).real {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  let μ : Measure Ω := P x
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let A : Set Ω := {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}
  let B : Set Ω := X (n + 1) ⁻¹' s
  have hXn_measF : Measurable[generatedFiltrationSpace X n] (X n) := by
    refine Measurable.of_comap_le ?_
    exact le_iSup_of_le n <| le_iSup_of_le le_rfl le_rfl
  have hA_measFiltration : MeasurableSet[generatedFiltrationSpace X n] A := by
    have hState :
        MeasurableSet[generatedFiltrationSpace X n] (X n ⁻¹' ({y} : Set E)) := by
      simpa using hXn_measF (MeasurableSet.singleton y)
    have hEq :
        A = (X n ⁻¹' ({y} : Set E)) ∩ {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
      ext ω
      simp [A]
    rw [hEq]
    exact hState.inter (measurableSet_firstReturnTimeTailInFiltration x n)
  have hA_sub : A ⊆ {ω | X n ω = y} := by
    intro ω hω
    exact hω.1
  have hA_meas : MeasurableSet A := by
    exact (generatedFiltrationSpace_le_ambient X hReal.measurable_process n) _
      hA_measFiltration
  have hB_meas : MeasurableSet B := by
    simpa [B] using (hReal.measurable_process (n + 1)) hs
  have hMarkovGenerated :
      μ⟦B | generatedFiltrationSpace X n⟧ =ᵐ[μ]
        fun ω ↦ ((κ 1) (X n ω)).real s := by
    simpa [μ, B, add_comm] using
      hReal.markov_property x hs n 1
  have hIndicatorIntegrable : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  -- Proof comment: integrate the deterministic-time Markov identity over the before-return
  -- history event and freeze the transition row at `y` because `A` already forces `X n = y`.
  calc
    μ.real {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s}
        = ∫ ω in A, (μ⟦B | generatedFiltrationSpace X n⟧) ω ∂ μ := by
            have hInterEq :
                A ∩ B = {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s} := by
              ext ω
              simp [A, B, and_assoc]
            rw [setIntegral_condExp
              (generatedFiltrationSpace_le_ambient X hReal.measurable_process n)
              hIndicatorIntegrable hA_measFiltration, ← integral_indicator hA_meas]
            symm
            rw [← hInterEq]
            simpa [A, B, Set.indicator_indicator, Set.inter_assoc, Set.inter_left_comm,
              Set.inter_comm, smul_eq_mul] using
              integral_indicator_const (1 : ℝ) (hA_meas.inter hB_meas)
    _ = ∫ ω in A, ((κ 1) (X n ω)).real s ∂ μ := by
          exact integral_congr_ae hMarkovGenerated.restrict
    _ = ∫ _ in A, ((κ 1) y s).toReal ∂ μ := by
          refine integral_congr_ae ?_
          filter_upwards [self_mem_ae_restrict hA_meas] with ω hω
          have hω' : X n ω = y := hA_sub hω
          rw [hω']
          simp [Measure.real_def]
    _ = ((κ 1) y s).toReal * μ.real A := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- The singleton-target deterministic-time Markov factorization is the
special case of the measurable-target bridge above. -/
private lemma measure_inter_beforeReturn_step_eq_mulReal
    (x y z : E) (n : ℕ) :
    (P x : Measure Ω).real {ω |
        X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω = z} =
      ((κ 1) y ({z} : Set E)).toReal *
        (P x : Measure Ω).real {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  -- Proof comment: specialize the measurable-target identity to the singleton target `{z}`.
  let s : Set E := {z}
  have h :
      (P x : Measure Ω).real {ω |
          X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s} =
        ((κ 1) y s).toReal *
          (P x : Measure Ω).real {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
    measure_inter_beforeReturn_step_mem_eq_mulReal x y (by
      simp [s]) n
  simpa [s, Set.mem_singleton_iff] using h

/-- The measurable-target version of the deterministic-time Markov law
in `ℝ≥0∞`. -/
private lemma measure_inter_beforeReturn_step_mem_eq_mul
    (x y : E) {s : Set E} (hs : MeasurableSet s) (n : ℕ) :
    (P x : Measure Ω) {ω |
        X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s} =
      ((κ 1) y s) *
        (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  have hstep :
      (P x : Measure Ω).real {ω |
          X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s} =
        ((κ 1) y s).toReal *
          (P x : Measure Ω).real {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
    measure_inter_beforeReturn_step_mem_eq_mulReal x y hs n
  have hleft_ne_top :
      (P x : Measure Ω) {ω |
          X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s} ≠ ⊤ :=
    measure_ne_top _ _
  have hkernel_ne_top : κ 1 y s ≠ ⊤ := by
    rw [← (inferInstance : IsMarkovProcessRealization κ P X).transition_eq y 1]
    exact measure_ne_top _ _
  have hright_ne_top :
      ((κ 1) y s) *
          (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} ≠ ⊤ :=
    ENNReal.mul_ne_top hkernel_ne_top (measure_ne_top _ _)
  -- Proof comment: finiteness of both event masses lets us transfer the real-valued identity back
  -- to `ℝ≥0∞`.
  exact (ENNReal.toReal_eq_toReal_iff' hleft_ne_top hright_ne_top).mp <| by
    simpa [Measure.real_def, ENNReal.toReal_mul, measure_ne_top _ _, measure_ne_top _ _] using
      (measure_inter_beforeReturn_step_mem_eq_mulReal x y hs n)

/-- If a time-`n` slice already pins down `X n = y`, then intersecting
it with the one-step future singleton event factors through the deterministic-time Markov law. -/
private lemma measure_inter_beforeReturn_step_eq_mul
    (x y z : E) (n : ℕ) :
    (P x : Measure Ω) {ω |
        X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω = z} =
      ((κ 1) y ({z} : Set E)) *
        (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  -- Proof comment: specialize the measurable-target `ℝ≥0∞` factorization to the singleton set
  -- `{z}`.
  let s : Set E := {z}
  have h :
      (P x : Measure Ω) {ω |
          X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s} =
        ((κ 1) y s) *
          (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
    measure_inter_beforeReturn_step_mem_eq_mul x y (by
      simp [s]) n
  simpa [s, Set.mem_singleton_iff] using h

/-- At fixed time `n`, summing the state slices that flow into `z` in
one step recovers the probability of being at `z` at time `n + 1` before the return to `x`. -/
private lemma tsum_stateSliceStepProbabilities_eq
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x z : E) (n : ℕ) :
    ∑' y : E, (P x : Measure Ω) {ω |
        X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω = z} =
      (P x : Measure Ω) {ω | X (n + 1) ω = z ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let A : E → Set Ω := fun y ↦ {ω |
    X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω = z}
  have hPairwise : Pairwise fun y₁ y₂ ↦ Disjoint (A y₁) (A y₂) := by
    intro y₁ y₂ hy
    refine Set.disjoint_left.2 ?_
    intro ω hω₁ hω₂
    exact hy (hω₁.1.symm.trans hω₂.1)
  have hMeas : ∀ y : E, MeasurableSet (A y) := by
    intro y
    have hXn : MeasurableSet (X n ⁻¹' ({y} : Set E)) := by
      simpa using hReal.measurable_process n (measurableSet_singleton y)
    have hTail : MeasurableSet {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
      measurableSet_firstReturnTimeTail (κ := κ) (P := P) (X := X) x n
    have hNext : MeasurableSet (X (n + 1) ⁻¹' ({z} : Set E)) := by
      simpa using hReal.measurable_process (n + 1) (measurableSet_singleton z)
    have hEq :
        A y =
          (X n ⁻¹' ({y} : Set E)) ∩
            ({ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} ∩ X (n + 1) ⁻¹' ({z} : Set E)) := by
      ext ω
      simp [A]
    rw [hEq]
    exact hXn.inter (hTail.inter hNext)
  have hUnion :
      (⋃ y : E, A y) = {ω | X (n + 1) ω = z ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
    ext ω
    constructor
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨y, hy⟩
      exact ⟨hy.2.2, hy.2.1⟩
    · intro hω
      refine Set.mem_iUnion.2 ⟨X n ω, ?_⟩
      exact ⟨rfl, hω.2, hω.1⟩
  -- Proof comment: the current-state slices are pairwise disjoint and cover the target event.
  rw [← hUnion]
  symm
  exact measure_iUnion hPairwise hMeas

/-- At fixed time `n`, summing the state slices whose next step lands
in a measurable set `s` recovers the before-return probability of hitting `s` at time `n + 1`.
-/
private lemma tsum_stateSliceStepProbabilities_mem_eq
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) {s : Set E} (hs : MeasurableSet s) (n : ℕ) :
    ∑' y : E, (P x : Measure Ω) {ω |
        X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s} =
      (P x : Measure Ω) {ω | X (n + 1) ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let A : E → Set Ω := fun y ↦ {ω |
    X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s}
  have hPairwise : Pairwise fun y₁ y₂ ↦ Disjoint (A y₁) (A y₂) := by
    intro y₁ y₂ hy
    refine Set.disjoint_left.2 ?_
    intro ω hω₁ hω₂
    exact hy (hω₁.1.symm.trans hω₂.1)
  have hMeas : ∀ y : E, MeasurableSet (A y) := by
    intro y
    have hXn : MeasurableSet (X n ⁻¹' ({y} : Set E)) := by
      simpa using hReal.measurable_process n (measurableSet_singleton y)
    have hTail : MeasurableSet {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
      measurableSet_firstReturnTimeTail (κ := κ) (P := P) (X := X) x n
    have hNext : MeasurableSet (X (n + 1) ⁻¹' s) := by
      simpa using hReal.measurable_process (n + 1) hs
    have hEq :
        A y =
          (X n ⁻¹' ({y} : Set E)) ∩
            ({ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} ∩ X (n + 1) ⁻¹' s) := by
      ext ω
      simp [A]
    rw [hEq]
    exact hXn.inter (hTail.inter hNext)
  have hUnion :
      (⋃ y : E, A y) = {ω | X (n + 1) ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
    ext ω
    constructor
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨y, hy⟩
      exact ⟨hy.2.2, hy.2.1⟩
    · intro hω
      refine Set.mem_iUnion.2 ⟨X n ω, ?_⟩
      exact ⟨rfl, hω.2, hω.1⟩
  -- Proof comment: the state slices are pairwise disjoint and their union is the target event.
  rw [← hUnion]
  symm
  exact measure_iUnion hPairwise hMeas

/-- Summing the time-`n` state slices over a measurable set `s`
recovers the probability of being in `s` at time `n` before the return to `x`. -/
private lemma tsum_stateSliceProbabilities_mem_eq
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) {s : Set E} (_hs : MeasurableSet s) (n : ℕ) :
    ∑' y : E,
      Set.indicator s
        (fun y ↦ (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}) y =
      (P x : Measure Ω) {ω | X n ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  classical
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let A : s → Set Ω := fun y ↦ {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}
  have hPairwise : Pairwise fun y₁ y₂ ↦ Disjoint (A y₁) (A y₂) := by
    intro y₁ y₂ hy
    refine Set.disjoint_left.2 ?_
    intro ω hω₁ hω₂
    exact hy <| Subtype.ext (hω₁.1.symm.trans hω₂.1)
  have hMeas : ∀ y : s, MeasurableSet (A y) := by
    intro y
    have hState : MeasurableSet (X n ⁻¹' ({(y : E)} : Set E)) := by
      simpa using hReal.measurable_process n (MeasurableSet.singleton (y : E))
    have hTail : MeasurableSet {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
      measurableSet_firstReturnTimeTail (κ := κ) (P := P) (X := X) x n
    rw [show A y = (X n ⁻¹' ({(y : E)} : Set E)) ∩ {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} by
      ext ω
      simp [A]]
    exact hState.inter hTail
  have hUnion :
      (⋃ y : s, A y) = {ω | X n ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
    ext ω
    constructor
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨y, hy⟩
      have hstate : X n ω = y := hy.1
      exact ⟨by simp [hstate], hy.2⟩
    · intro hω
      refine Set.mem_iUnion.2 ⟨⟨X n ω, hω.1⟩, ?_⟩
      exact ⟨rfl, hω.2⟩
  -- Proof comment: the set event is the disjoint union of the singleton state slices over the
  -- subtype `s`; convert that subtype sum back to the ambient indicator series with `tsum_subtype`.
  calc
    ∑' y : E,
        Set.indicator s
          (fun y ↦ (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}) y
      = ∑' y : s, (P x : Measure Ω) (A y) := by
          symm
          simpa [A, Set.indicator_apply] using
            (tsum_subtype (s := s)
              (f := fun y : E ↦
                (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}))
    _ = (P x : Measure Ω) (⋃ y : s, A y) := (measure_iUnion hPairwise hMeas).symm
    _ = (P x : Measure Ω) {ω | X n ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by rw [hUnion]

/-- Evaluating `μ_x` on a measurable set rewrites the weighted counting
measure as the before-return state series over that set. -/
private lemma returnCycleOccupationMeasure_apply
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) {s : Set E} (hs : MeasurableSet s) :
    (returnCycleOccupationMeasure P X x) s =
      ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  classical
  -- Proof comment: evaluate `μ_x` as a weighted counting measure, commute the count integral with
  -- the time series, and collapse each fixed-time state sum to the set event `X n ∈ s`.
  calc
    (returnCycleOccupationMeasure P X x) s
      = ∫⁻ y, Set.indicator s (returnCycleOccupationMass P X x) y ∂Measure.count := by
          rw [returnCycleOccupationMeasure, withDensity_apply _ hs]
          simp [hs]
    _ = ∫⁻ y, ∑' n : ℕ,
          Set.indicator s
            (fun y ↦ (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}) y
          ∂Measure.count := by
          refine lintegral_congr_ae ?_
          filter_upwards [] with y
          by_cases hy : y ∈ s
          · simp [returnCycleOccupationMass, hy]
          · simp [hy]
    _ = ∑' n : ℕ,
          ∫⁻ y,
            Set.indicator s
              (fun y ↦ (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}) y
            ∂Measure.count := by
          rw [lintegral_tsum fun n ↦
            (Measurable.of_discrete :
              Measurable fun y : E ↦
                Set.indicator s
                  (fun y ↦
                    (P x : Measure Ω)
                      {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}) y).aemeasurable]
    _ = ∑' n : ℕ,
          ∑' y : E,
            Set.indicator s
              (fun y ↦ (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}) y := by
          refine tsum_congr fun n ↦ ?_
          rw [lintegral_count]
    _ = ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
          refine tsum_congr fun n ↦ ?_
          exact tsum_stateSliceProbabilities_mem_eq (κ := κ) (P := P) (X := X) x hs n

/-- Evaluating the composed measure `μ_x.bind (κ 1)` on a measurable
set rewrites it as the shifted before-return series. -/
private lemma comp_returnCycleOccupationMeasure_apply
    (x : E) {s : Set E} (hs : MeasurableSet s) :
    (((returnCycleOccupationMeasure P X x).bind (κ 1)) s) =
      ∑' n : ℕ, (P x : Measure Ω) {ω |
        X (n + 1) ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  classical
  -- Route correction: expand the composed measure on the countable discrete state space first,
  -- then insert the deterministic-time Markov factorization before commuting the time/state sums.
  rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hs]
  calc
    ∑' y : E, (returnCycleOccupationMeasure P X x) {y} * (κ 1) y s
      = ∑' y : E, returnCycleOccupationMass P X x y * (κ 1) y s := by
          refine tsum_congr fun y ↦ ?_
          rw [returnCycleOccupationMeasure_apply_singleton]
    _ = ∑' y : E, ∑' n : ℕ,
          (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} * (κ 1) y s := by
          refine tsum_congr fun y ↦ ?_
          rw [returnCycleOccupationMass, ENNReal.tsum_mul_right]
    _ = ∑' n : ℕ, ∑' y : E,
          (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} * (κ 1) y s := by
          exact ENNReal.tsum_comm
    _ = ∑' n : ℕ, ∑' y : E,
          (P x : Measure Ω) {ω |
            X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω ∈ s} := by
          refine tsum_congr fun n ↦ ?_
          refine tsum_congr fun y ↦ ?_
          simpa [mul_comm] using
            (measure_inter_beforeReturn_step_mem_eq_mul (P := P) (X := X) (κ := κ) x y hs n).symm
    _ = ∑' n : ℕ, (P x : Measure Ω) {ω |
          X (n + 1) ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
          refine tsum_congr fun n ↦ ?_
          exact tsum_stateSliceStepProbabilities_mem_eq (P := P) (X := X) (κ := κ) x hs n

/-- The singleton mass of the composed measure
`(returnCycleOccupationMeasure P X x).bind (κ 1)` is the one-step before-return series. -/
private lemma comp_returnCycleOccupationMeasure_apply_singleton
    (x z : E) :
    (((returnCycleOccupationMeasure P X x).bind (κ 1)) {z}) =
      ∑' n : ℕ, (P x : Measure Ω) {ω |
        X (n + 1) ω = z ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  -- Proof comment: specialize the measurable-set formula to the singleton `{z}`.
  simpa [Set.mem_singleton_iff] using
    comp_returnCycleOccupationMeasure_apply (P := P) (X := X) (κ := κ) x
      (measurableSet_singleton z)

omit [Countable E] in
/-- Before the first positive return to `x`, the path only contributes
to the occupation mass of `x` at time `0`. -/
private lemma returnCycleOccupationMass_self_eq_one
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) :
    returnCycleOccupationMass P X x x = 1 := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  have hinit :
      (P x : Measure Ω) {ω | X 0 ω = x} = 1 := by
    have hpreimage : {ω | X 0 ω = x} = X 0 ⁻¹' ({x} : Set E) := by
      ext ω
      simp
    rw [hpreimage, ← Measure.map_apply (hReal.measurable_process 0) (MeasurableSet.singleton x)]
    rw [hReal.initial_eq x]
    simp
  have hterm0 :
      (P x : Measure Ω) {ω | X 0 ω = x ∧ (0 : ℕ∞) < iteratedEntranceTime X x 1 ω} = 1 := by
    have hτpos : ∀ ω : Ω, (0 : ℕ∞) < iteratedEntranceTime X x 1 ω := by
      intro ω
      have hτge1 : (1 : ℕ∞) ≤ iteratedEntranceTime X x 1 ω := by
        have h : (1 : ℕ) ≤ MeasureTheory.hittingAfter X ({x} : Set E) 1 ω := le_hittingAfter ω
        simpa [iteratedEntranceTime_one] using! h
      exact lt_of_lt_of_le (by simp) hτge1
    have hEq :
        {ω | X 0 ω = x ∧ (0 : ℕ∞) < iteratedEntranceTime X x 1 ω} = {ω | X 0 ω = x} := by
      ext ω
      constructor
      · intro hω
        exact hω.1
      · intro hω
        exact ⟨hω, hτpos ω⟩
    rw [hEq]
    exact hinit
  have htailZero :
      ∀ m : ℕ,
        ite (m = 0) 0
            ((P x : Measure Ω) {ω | X m ω = x ∧ (m : ℕ∞) < iteratedEntranceTime X x 1 ω}) = 0 := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨n, rfl⟩
      have hempty :
          {ω | X (n + 1) ω = x ∧ (((n + 1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} = ∅ := by
        ext ω
        constructor
        · intro hω
          have hle : iteratedEntranceTime X x 1 ω ≤ n + 1 := by
            have h :
                MeasureTheory.hittingAfter X ({x} : Set E) 1 ω ≤ n + 1 :=
              hittingAfter_le_of_mem (by simp) (by simpa [Set.mem_singleton_iff] using hω.1)
            simpa [iteratedEntranceTime_one] using! h
          exact False.elim <| (not_lt_of_ge hle) hω.2
        · simp
      rw [hempty]
      simp
  have htailTsum :
      (∑' m : ℕ,
        ite (m = 0) 0 ((P x : Measure Ω) {ω | X m ω = x ∧ (m : ℕ∞) < iteratedEntranceTime X x 1 ω})) = 0 := by
    exact ENNReal.tsum_eq_zero.2 htailZero
  have hterm0' :
      (P x : Measure Ω) {ω | X 0 ω = x ∧ ((0 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω} = 1 := by
    simpa using hterm0
  have htailTsum' :
      (∑' i : ℕ,
        if i = 0 then 0 else (P x : Measure Ω) {ω | X i ω = x ∧ (i : ℕ∞) < iteratedEntranceTime X x 1 ω}) = 0 := by
    simpa using htailTsum
  -- Proof comment: the initial time contributes mass `1`, and every later diagonal slice is
  -- empty because a return at time `m > 0` would contradict `m < τ_x^1`.
  rw [returnCycleOccupationMass, ENNReal.tsum_eq_add_tsum_ite 0, hterm0']
  have hsum1 :
      1 + (∑' i : ℕ,
        if i = 0 then 0 else (P x : Measure Ω) {ω | X i ω = x ∧ (i : ℕ∞) < iteratedEntranceTime X x 1 ω}) =
          1 + 0 := congrArg (fun t : ℝ≥0∞ ↦ 1 + t) htailTsum'
  simpa using hsum1

omit [Countable E] [MeasurableSpace Ω] [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- The event `{ω | X (n + 1) ω = x ∧ n < τ_x^1(ω)}` is exactly the
exact first-return slice `{ω | τ_x^1(ω) = n + 1}`. -/
private lemma step_beforeReturn_self_iff_firstReturn_eq
    (x : E) (n : ℕ) (ω : Ω) :
    X (n + 1) ω = x ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ↔ iteratedEntranceTime X x 1 ω = n + 1 := by
  constructor
  · rintro ⟨hstate, htail⟩
    have hle : iteratedEntranceTime X x 1 ω ≤ n + 1 := by
      have h : MeasureTheory.hittingAfter X ({x} : Set E) 1 ω ≤ n + 1 :=
        hittingAfter_le_of_mem (by simp) (by simpa [Set.mem_singleton_iff] using hstate)
      simpa [iteratedEntranceTime_one] using! h
    have hlt_top : iteratedEntranceTime X x 1 ω < ⊤ :=
      lt_of_le_of_lt hle (by simp)
    let m := ENat.lift (iteratedEntranceTime X x 1 ω) hlt_top
    have hm_eq : (m : ℕ∞) = iteratedEntranceTime X x 1 ω :=
      ENat.natCast_lift (iteratedEntranceTime X x 1 ω) hlt_top
    have hm_le : m ≤ n + 1 := by
      simpa [m, hm_eq] using hle
    have hn_lt_m : n < m := by
      simpa [m, hm_eq] using htail
    have hm : m = n + 1 := Nat.le_antisymm hm_le (Nat.succ_le_of_lt hn_lt_m)
    calc
      iteratedEntranceTime X x 1 ω = (m : ℕ∞) := hm_eq.symm
      _ = n + 1 := by simp [hm]
  · intro hτ
    have hne_top : iteratedEntranceTime X x 1 ω ≠ ⊤ := by
      simp [hτ]
    have hmem :
        X ((iteratedEntranceTime X x 1 ω).untopA) ω = x := by
      have h :
          X (MeasureTheory.hittingAfter X ({x} : Set E) 1 ω).untopA ω ∈ ({x} : Set E) :=
        hittingAfter_mem_set_of_ne_top (by simpa [iteratedEntranceTime_one] using! hne_top)
      simpa [iteratedEntranceTime_one, Set.mem_singleton_iff] using! h
    have huntop : (iteratedEntranceTime X x 1 ω).untopA = n + 1 := by
      rw [WithTop.untopA_eq_untop hne_top]
      simpa [ENat.lift, hτ] using (ENat.lift_natCast (n + 1))
    have hstate : X (n + 1) ω = x := by
      simpa [huntop] using hmem
    have htail : (n : ℕ∞) < iteratedEntranceTime X x 1 ω := by
      simpa [hτ] using (show (n : ℕ∞) < n + 1 by exact_mod_cast Nat.lt_succ_self n)
    exact ⟨hstate, htail⟩

omit [Countable E] [MeasurableSpace Ω] [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- If `z ≠ x`, then reaching `z` at time `n + 1` before the return to
`x` is equivalent to still being before the return at time `n + 1`. -/
private lemma nextStepBeforeReturn_eq_succTail_of_ne
    (x z : E) (hz : z ≠ x) (n : ℕ) :
    {ω | X (n + 1) ω = z ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} =
      {ω | X (n + 1) ω = z ∧ ((n + 1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  ext ω
  constructor
  · rintro ⟨hstate, htail⟩
    have hstate_ne : X (n + 1) ω ≠ x := by
      intro hx
      exact hz (hstate.symm.trans hx)
    have hsuccTail : (((n + 1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω) := by
      by_contra hnot
      have hle : iteratedEntranceTime X x 1 ω ≤ n + 1 := le_of_not_gt hnot
      have hlt_top : iteratedEntranceTime X x 1 ω < ⊤ := lt_of_le_of_lt hle (by simp)
      let m := ENat.lift (iteratedEntranceTime X x 1 ω) hlt_top
      have hm_eq : (m : ℕ∞) = iteratedEntranceTime X x 1 ω :=
        ENat.natCast_lift (iteratedEntranceTime X x 1 ω) hlt_top
      have hm_le : m ≤ n + 1 := by
        simpa [m, hm_eq] using hle
      have hn_lt_m : n < m := by
        simpa [m, hm_eq] using htail
      have hm : m = n + 1 := Nat.le_antisymm hm_le (Nat.succ_le_of_lt hn_lt_m)
      have hτeq : iteratedEntranceTime X x 1 ω = n + 1 := by
        calc
          iteratedEntranceTime X x 1 ω = (m : ℕ∞) := hm_eq.symm
          _ = n + 1 := by simp [hm]
      have hx :
          X (n + 1) ω = x :=
        (step_beforeReturn_self_iff_firstReturn_eq x n ω).2 hτeq |>.1
      exact hstate_ne hx
    exact ⟨hstate, hsuccTail⟩
  · rintro ⟨hstate, htail⟩
    exact ⟨hstate, lt_trans (by exact_mod_cast Nat.lt_succ_self n) htail⟩

/-- The exact first-return probabilities sum to `1` when `x` is
recurrent. -/
private lemma tsum_firstReturnProbabilities_eq_one
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) (hx : IsRecurrentState P X x) :
    ∑' n : ℕ, (P x : Measure Ω) {ω | iteratedEntranceTime X x 1 ω = n + 1} = 1 := by
  let μ : Measure Ω := P x
  let A : ℕ → Set Ω := fun n ↦ {ω | iteratedEntranceTime X x 1 ω = n + 1}
  have hPairwise : Pairwise fun m n ↦ Disjoint (A m) (A n) := by
    intro m n hmn
    refine Set.disjoint_left.2 ?_
    intro ω hωm hωn
    have hm : iteratedEntranceTime X x 1 ω = m + 1 := by
      simpa [A] using hωm
    have hn : iteratedEntranceTime X x 1 ω = n + 1 := by
      simpa [A] using hωn
    have hsuc : m + 1 = n + 1 := ENat.natCast_inj.mp (hm.symm.trans hn)
    exact hmn (Nat.succ.inj hsuc)
  have hMeas : ∀ n : ℕ, MeasurableSet (A n) := by
    intro n
    have hEq :
        A n = {ω | X (n + 1) ω = x ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
      ext ω
      simpa [A] using (step_beforeReturn_self_iff_firstReturn_eq x n ω).symm
    rw [hEq]
    have hState : MeasurableSet (X (n + 1) ⁻¹' ({x} : Set E)) := by
      simpa using
        (inferInstance : IsMarkovProcessRealization κ P X).measurable_process (n + 1)
          (measurableSet_singleton x)
    have hTail : MeasurableSet {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
      measurableSet_firstReturnTimeTail (κ := κ) (P := P) (X := X) x n
    rw [show {ω | X (n + 1) ω = x ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} =
      (X (n + 1) ⁻¹' ({x} : Set E)) ∩ {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} by
      ext ω
      simp]
    exact hState.inter hTail
  have hUnion :
      (⋃ n : ℕ, A n) = {ω | iteratedEntranceTime X x 1 ω < ⊤} := by
    ext ω
    constructor
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨n, hn⟩
      simp [A] at hn
      simp [hn]
    · intro hω
      let m := ENat.lift (iteratedEntranceTime X x 1 ω) hω
      have hm_eq : (m : ℕ∞) = iteratedEntranceTime X x 1 ω :=
        ENat.natCast_lift (iteratedEntranceTime X x 1 ω) hω
      have hτge1 : (1 : ℕ∞) ≤ iteratedEntranceTime X x 1 ω := by
        have h : (1 : ℕ) ≤ MeasureTheory.hittingAfter X ({x} : Set E) 1 ω := le_hittingAfter ω
        simpa [iteratedEntranceTime_one] using! h
      have hm_pos : 0 < m := by
        have hm_ge1 : 1 ≤ m := by
          simpa [m, hm_eq] using hτge1
        exact lt_of_lt_of_le (by simp) hm_ge1
      rcases Nat.exists_eq_succ_of_ne_zero hm_pos.ne' with ⟨n, hm⟩
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      calc
        iteratedEntranceTime X x 1 ω = (m : ℕ∞) := hm_eq.symm
        _ = n + 1 := by simp [hm]
  have hhit :
      μ {ω | iteratedEntranceTime X x 1 ω < ⊤} = 1 := by
    have hEq :
        {ω | iteratedEntranceTime X x 1 ω < ⊤} = {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} := by
      ext ω
      simpa [iteratedEntranceTime_one] using! (hittingAfter_singleton_lt_top_iff X x ω)
    have hrec :
        μ.real {ω | iteratedEntranceTime X x 1 ω < ⊤} = 1 := by
      simpa [μ, IsRecurrentState, everHitsProbability_def, hEq] using hx
    exact (ENNReal.toReal_eq_one_iff _).mp hrec
  -- Proof comment: the finite return event decomposes into pairwise disjoint exact-return slices,
  -- and recurrence makes the total mass of that union equal to `1`.
  calc
    ∑' n : ℕ, μ (A n) = μ (⋃ n : ℕ, A n) := (measure_iUnion hPairwise hMeas).symm
    _ = μ {ω | iteratedEntranceTime X x 1 ω < ⊤} := by rw [hUnion]
    _ = 1 := hhit

omit [MeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E] in
/-- If the measurable set `s` does not contain `x`, then reaching `s`
at time `n + 1` before the return to `x` is equivalent to still being before the return at time
`n + 1`. -/
private lemma nextStepBeforeReturn_mem_eq_succTail_of_not_mem
    (x : E) {s : Set E} (hx : x ∉ s) (n : ℕ) :
    {ω | X (n + 1) ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} =
      {ω | X (n + 1) ω ∈ s ∧ ((n + 1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  ext ω
  constructor
  · rintro ⟨hstate, htail⟩
    have hsuccTail : (((n + 1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω) := by
      by_contra hnot
      have hle : iteratedEntranceTime X x 1 ω ≤ n + 1 := le_of_not_gt hnot
      have hlt_top : iteratedEntranceTime X x 1 ω < ⊤ := lt_of_le_of_lt hle (by simp)
      let m := ENat.lift (iteratedEntranceTime X x 1 ω) hlt_top
      have hm_eq : (m : ℕ∞) = iteratedEntranceTime X x 1 ω :=
        ENat.natCast_lift (iteratedEntranceTime X x 1 ω) hlt_top
      have hm_le : m ≤ n + 1 := by
        simpa [m, hm_eq] using hle
      have hn_lt_m : n < m := by
        simpa [m, hm_eq] using htail
      have hm : m = n + 1 := Nat.le_antisymm hm_le (Nat.succ_le_of_lt hn_lt_m)
      have hτeq : iteratedEntranceTime X x 1 ω = n + 1 := by
        calc
          iteratedEntranceTime X x 1 ω = (m : ℕ∞) := hm_eq.symm
          _ = n + 1 := by simp [hm]
      have hxstate :
          X (n + 1) ω = x :=
        (step_beforeReturn_self_iff_firstReturn_eq x n ω).2 hτeq |>.1
      exact hx (by simpa [hxstate] using hstate)
    exact ⟨hstate, hsuccTail⟩
  · rintro ⟨hstate, htail⟩
    exact ⟨hstate, lt_trans (by exact_mod_cast Nat.lt_succ_self n) htail⟩

/-- On a measurable set avoiding `x`, the composed excursion measure
already agrees with `μ_x`. -/
private lemma comp_returnCycleOccupationMeasure_apply_eq_of_not_mem
    (x : E) {s : Set E} (hs : MeasurableSet s) (hx : x ∉ s) :
    (((returnCycleOccupationMeasure P X x).bind (κ 1)) s) = (returnCycleOccupationMeasure P X x) s := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let f : ℕ → ℝ≥0∞ := fun n ↦
    (P x : Measure Ω) {ω | X n ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}
  have hτpos : ∀ ω : Ω, ((0 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω := by
    intro ω
    have hτge1 : (1 : ℕ∞) ≤ iteratedEntranceTime X x 1 ω := by
      have h : (1 : ℕ) ≤ MeasureTheory.hittingAfter X ({x} : Set E) 1 ω := le_hittingAfter ω
      simpa [iteratedEntranceTime_one] using! h
    exact lt_of_lt_of_le (by simp) hτge1
  have hzero : f 0 = 0 := by
    have hEq :
        {ω | X 0 ω ∈ s ∧ (((0 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} = X 0 ⁻¹' s := by
      ext ω
      constructor
      · intro hω
        exact hω.1
      · intro hω
        exact ⟨hω, hτpos ω⟩
    -- Proof comment: the initial law is concentrated at `x`, so the initial term vanishes when
    -- `s` avoids `x`.
    dsimp [f]
    rw [hEq, ← Measure.map_apply (hReal.measurable_process 0) hs, hReal.initial_eq x]
    exact (dirac_eq_zero_iff_notMem hs).2 hx
  have hshift :
      (∑' n : ℕ, (P x : Measure Ω) {ω |
          X (n + 1) ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}) =
        ∑' n : ℕ, f (n + 1) := by
    -- Proof comment: off the diagonal `x ∉ s`, the next-step event is the shifted tail event.
    refine tsum_congr fun n ↦ ?_
    exact congrArg (fun t : Set Ω ↦ (P x : Measure Ω) t)
      (nextStepBeforeReturn_mem_eq_succTail_of_not_mem (x := x) (s := s) hx n)
  have htail :
      ∑' n : ℕ, f (n + 1) = ∑' n : ℕ, f n := by
    -- Proof comment: split the nonnegative series into its initial term and tail, then remove the
    -- zero initial term.
    calc
      ∑' n : ℕ, f (n + 1) = f 0 + ∑' n : ℕ, f (n + 1) := by simp [hzero]
      _ = ∑' n : ℕ, f n := by
            symm
            simpa using (tsum_eq_zero_add' (f := f) ENNReal.summable)
  -- Proof comment: the measurable-set formulas reduce the whole statement to the shifted-series
  -- identity proved above.
  calc
    (((returnCycleOccupationMeasure P X x).bind (κ 1)) s)
      = ∑' n : ℕ, (P x : Measure Ω) {ω |
          X (n + 1) ω ∈ s ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
        comp_returnCycleOccupationMeasure_apply (P := P) (X := X) (κ := κ) x hs
    _ = ∑' n : ℕ, f (n + 1) := hshift
    _ = ∑' n : ℕ, f n := htail
    _ = (returnCycleOccupationMeasure P X x) s := by
          symm
          exact returnCycleOccupationMeasure_apply (P := P) (X := X) (κ := κ) x hs

end

-- The deterministic-time Markov law gives the shifted occupation series. The shift removes
-- the initial visit to x and adds the first positive return, whose probability is one.
/-- On a countable discrete state space, if `x` is recurrent, then the measure
`returnCycleOccupationMeasure P X x` is invariant under the one-step kernel `κ 1` of the Markov
realization. Its singleton masses count the expected visits before the first positive return to
`x`. -/
theorem recurrentState_returnCycleOccupationMeasure_comp_eq
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization κ P X] [Countable E]
    {x : E} (hx : IsRecurrentState P X x) :
    Kernel.Invariant (κ 1) (returnCycleOccupationMeasure P X x) := by
  rw [Kernel.Invariant]
  ext s hs
  by_cases hxs : x ∈ s
  · let t : Set E := s \ {x}
    have ht : MeasurableSet t := hs.diff (measurableSet_singleton x)
    have hxt : x ∉ t := by
      simp [t]
    have hdisj : Disjoint ({x} : Set E) t := by
      refine Set.disjoint_left.2 ?_
      intro y hy1 hy2
      exact hy2.2 hy1
    have hsplit : ({x} : Set E) ∪ t = s := by
      ext y
      by_cases hy : y = x
      · subst hy
        simp [t, hxs]
      · simp [t, hy]
    have hsingletonComp : (((returnCycleOccupationMeasure P X x).bind (κ 1)) {x}) = 1 := by
      -- Proof comment: the singleton `{x}` branch is exactly the exact first-return partition.
      calc
        (((returnCycleOccupationMeasure P X x).bind (κ 1)) {x})
          = ∑' n : ℕ, (P x : Measure Ω) {ω |
              X (n + 1) ω = x ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
            comp_returnCycleOccupationMeasure_apply_singleton
              (P := P) (X := X) (κ := κ) x x
        _ = ∑' n : ℕ, (P x : Measure Ω) {ω | iteratedEntranceTime X x 1 ω = n + 1} := by
              refine tsum_congr fun n ↦ ?_
              exact congrArg (fun t : Set Ω ↦ (P x : Measure Ω) t) <| by
                ext ω
                simpa using (step_beforeReturn_self_iff_firstReturn_eq (X := X) x n ω)
        _ = 1 := tsum_firstReturnProbabilities_eq_one (P := P) (X := X) (κ := κ) x hx
    have hsingletonMass : (returnCycleOccupationMeasure P X x) {x} = 1 := by
      -- Proof comment: the excursion mass at `x` is the unique initial visit before the first
      -- positive return.
      rw [returnCycleOccupationMeasure_apply_singleton]
      exact returnCycleOccupationMass_self_eq_one (P := P) (X := X) (κ := κ) x
    -- Proof comment: split `s` into `{x}` and the off-diagonal remainder `s \ {x}`, prove
    -- invariance on each piece, and reassemble by disjoint additivity.
    calc
      (((returnCycleOccupationMeasure P X x).bind (κ 1)) s)
        = (((returnCycleOccupationMeasure P X x).bind (κ 1)) (({x} : Set E) ∪ t)) := by rw [hsplit.symm]
      _ = (((returnCycleOccupationMeasure P X x).bind (κ 1)) {x}) + (((returnCycleOccupationMeasure P X x).bind (κ 1)) t) := by
            rw [measure_union hdisj ht]
      _ = 1 + (returnCycleOccupationMeasure P X x) t := by
            rw [hsingletonComp,
              comp_returnCycleOccupationMeasure_apply_eq_of_not_mem
                (P := P) (X := X) (κ := κ) x ht hxt]
      _ = (returnCycleOccupationMeasure P X x) {x} + (returnCycleOccupationMeasure P X x) t := by rw [hsingletonMass]
      _ = (returnCycleOccupationMeasure P X x) (({x} : Set E) ∪ t) := by
            symm
            exact measure_union hdisj ht
      _ = (returnCycleOccupationMeasure P X x) s := by rw [hsplit]
  · -- Proof comment: away from `x`, the shifted before-return series reindexes directly.
    exact comp_returnCycleOccupationMeasure_apply_eq_of_not_mem
      (P := P) (X := X) (κ := κ) x hs hxs

section

variable {κ : ℕ → Kernel E E}
variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [IsMarkovProcessRealization κ P X] [Countable E]

/-- Summing the time-`n` state-slice probabilities recovers the probability that the
first return to `x` occurs after time `n`. -/
private lemma tsum_stateSliceProbabilities_eq_tailProbability
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) (n : ℕ) :
    ∑' y : E,
      (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} =
      (P x : Measure Ω) {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  simpa only [Set.indicator_univ, Set.mem_univ, true_and] using
    (tsum_stateSliceProbabilities_mem_eq (κ := κ) (P := P) (X := X)
      x (s := Set.univ) MeasurableSet.univ n)

/-- The total excursion occupation mass agrees with the tail
probability series of `τ_[X, x]^1`. -/
private lemma tsum_returnCycleOccupationMass_eq_tsum_tailProbabilities
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) :
    ∑' y : E, returnCycleOccupationMass P X x y =
      ∑' n : ℕ, (P x : Measure Ω) {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  -- Proof comment: rewrite the outer state sum as a count integral, commute it past the time
  -- series, and collapse each fixed-time slice with the previous helper.
  calc
    ∑' y : E, returnCycleOccupationMass P X x y
      = ∫⁻ y, returnCycleOccupationMass P X x y ∂Measure.count := by
          rw [lintegral_count]
    _ = ∫⁻ y, ∑' n : ℕ,
          (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}
          ∂Measure.count := by
          rfl
    _ = ∑' n : ℕ,
          ∫⁻ y, (P x : Measure Ω) {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}
          ∂Measure.count := by
          rw [lintegral_tsum fun n ↦
            (Measurable.of_discrete :
              Measurable fun y : E ↦
                (P x : Measure Ω)
                  {ω | X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}).aemeasurable]
    _ = ∑' n : ℕ, (P x : Measure Ω) {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
          refine tsum_congr fun n ↦ ?_
          rw [lintegral_count]
          exact tsum_stateSliceProbabilities_eq_tailProbability
            (P := P) (X := X) (κ := κ) x n

/-- The return-cycle occupation measure has total mass
`𝔼_x[τ_x^1]`. -/
lemma returnCycleOccupationMeasure_univ_eq_expectedFirstReturnTime
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) :
    (returnCycleOccupationMeasure P X x) Set.univ = expectedFirstReturnTime P X x := by
  -- Proof comment: evaluate `withDensity` on `Set.univ`, rewrite the count integral as a series,
  -- and identify that series with the first-return tail expansion.
  calc
    (returnCycleOccupationMeasure P X x) Set.univ
      = ∫⁻ y, returnCycleOccupationMass P X x y ∂Measure.count := by
          rw [returnCycleOccupationMeasure, withDensity_apply _ MeasurableSet.univ,
            Measure.restrict_univ]
    _ = ∑' y : E, returnCycleOccupationMass P X x y := by
          rw [lintegral_count]
    _ = ∑' n : ℕ, (P x : Measure Ω) {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
          rw [tsum_returnCycleOccupationMass_eq_tsum_tailProbabilities
            (P := P) (X := X) (κ := κ) x]
    _ = expectedFirstReturnTime P X x := by
          symm
          exact expectedFirstReturnTime_eq_tsum_tailProbabilities
            (P := P) (X := X) (κ := κ) x

-- Proof sketch: identify the total mass of `returnCycleOccupationMeasure P X x` with the
-- expected first return time `𝔼_x[τ_x^1]`; positive recurrence makes this mass finite, and
-- scaling by its inverse normalizes the total mass to `1`.
/-- The excursion occupation measure `μ_x` divided by `𝔼_x[τ_x^1]` is a probability measure
for a positive recurrent state `x`. -/
theorem isProbabilityMeasure_smul_returnCycleOccupationMeasure
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) (hx : IsPositiveRecurrentState P X x) :
    IsProbabilityMeasure
      ((expectedFirstReturnTime P X x)⁻¹ • (returnCycleOccupationMeasure P X x)) := by
  -- The total mass is finite by positive recurrence and nonzero because the
  -- first return takes at least one step.
  refine isProbabilityMeasure_iff.2 ?_
  rw [Measure.smul_apply,
    returnCycleOccupationMeasure_univ_eq_expectedFirstReturnTime (κ := κ) (P := P) (X := X) x]
  exact ENNReal.inv_mul_cancel
    (ne_of_gt (zero_lt_one.trans_le (one_le_expectedFirstReturnTime (P := P) (X := X) x)))
    (ne_of_lt hx)

/-- The distribution `π_x := μ_x / 𝔼_x[τ_x^1]` obtained by normalizing the return-cycle
occupation measure of the state `x`. -/
@[expose]
def positiveRecurrentInvariantDistribution
    (x : E) (hx : IsPositiveRecurrentState P X x) : ProbabilityMeasure E :=
  ⟨(expectedFirstReturnTime P X x)⁻¹ • (returnCycleOccupationMeasure P X x),
    isProbabilityMeasure_smul_returnCycleOccupationMeasure
      (κ := κ) (P := P) (X := X) x hx⟩

/-- The underlying measure of the excursion law is the return-cycle occupation measure scaled
by the inverse expected first return time. -/
theorem coe_positiveRecurrentInvariantDistribution
    (x : E) (hx : IsPositiveRecurrentState P X x) :
    (positiveRecurrentInvariantDistribution (κ := κ) x hx : Measure E) =
      (expectedFirstReturnTime P X x)⁻¹ • returnCycleOccupationMeasure P X x := rfl

/-- On a countable discrete state space, the normalized excursion law of a positive recurrent
state `x` is invariant under the one-step kernel of the Markov realization. -/
theorem positiveRecurrentInvariantDistribution_invariant
    (x : E) (hx : IsPositiveRecurrentState P X x) :
    Kernel.Invariant (κ 1) (positiveRecurrentInvariantDistribution (κ := κ) x hx) := by
  have hrec := positiveRecurrentState_isRecurrentState (κ := κ) (P := P) (X := X) x hx
  have hraw := recurrentState_returnCycleOccupationMeasure_comp_eq (κ := κ) hrec
  rw [coe_positiveRecurrentInvariantDistribution]
  exact hraw.smul (expectedFirstReturnTime P X x)⁻¹

/-- The normalized return-cycle occupation law of a positive recurrent state gives strictly
positive mass to its starting state. -/
theorem positiveRecurrentInvariantDistribution_selfMass_pos
    (x : E) (hx : IsPositiveRecurrentState P X x) :
    0 < (positiveRecurrentInvariantDistribution (κ := κ) x hx : Measure E) ({x} : Set E) := by
  rw [coe_positiveRecurrentInvariantDistribution, Measure.smul_apply,
    returnCycleOccupationMeasure_apply_singleton,
    returnCycleOccupationMass_self_eq_one (κ := κ), smul_eq_mul, mul_one]
  exact ENNReal.inv_pos.2 (ne_of_lt hx)

/-- Each positive recurrent state `x` of a realized Markov chain on a countable discrete space
has a one-step invariant probability law assigning positive mass to `{x}`. -/
theorem existsInvariantDistribution_of_posRecurrent
    (x : E) (hx : IsPositiveRecurrentState P X x) :
    ∃ π : ProbabilityMeasure E, Kernel.Invariant (κ 1) (π : Measure E) ∧
      0 < (π : Measure E) ({x} : Set E) :=
  ⟨positiveRecurrentInvariantDistribution (κ := κ) x hx,
    positiveRecurrentInvariantDistribution_invariant (κ := κ) x hx,
    positiveRecurrentInvariantDistribution_selfMass_pos (κ := κ) x hx⟩

/-- Every state of a positive recurrent Markov chain on a countable discrete state space has
a normalized excursion law invariant under the one-step kernel `κ 1`. -/
theorem positiveRecurrentChain_invariantDistribution
    (hX : IsPositiveRecurrentMarkovChain P X) (x : E) :
    Kernel.Invariant (κ 1) (positiveRecurrentInvariantDistribution (κ := κ) x (hX x)) :=
  positiveRecurrentInvariantDistribution_invariant (κ := κ) x (hX x)

end

section

variable [Countable E]
variable {κ : ℕ → Kernel E E}
variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [IsMarkovProcessRealization κ P X]
variable {x y : E}

omit [MeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E] in
/-- Avoiding the state during the first `M` positive times is the strict tail event of its
first positive return time. -/
private lemma noHitHorizon_zero_eq_firstReturnTail
    (y : E) (M : ℕ) :
    noHitHorizon X y 0 M = {ω | (M : ℕ∞) < iteratedEntranceTime X y 1 ω} := by
  -- Proof comment: failing to hit `y` during the first `M` positive times is equivalent to saying
  -- that no visit to `y` occurs in the interval `1, …, M`, which is the same as `τ_y^1 > M`.
  ext ω
  constructor
  · intro hω
    change (M : ℕ∞) < iteratedEntranceTime X y 1 ω
    by_contra hle
    have hle' : iteratedEntranceTime X y 1 ω ≤ M := le_of_not_gt hle
    rcases (firstReturnTime_le_iff (X := X) y M ω).1 hle' with ⟨j, hj, hjEq⟩
    exact hω j hj.1 hj.2 (by simpa [zero_add] using hjEq)
  · intro hω m hm1 hmM hmEq
    have hle : iteratedEntranceTime X y 1 ω ≤ M :=
      (firstReturnTime_le_iff (X := X) y M ω).2 ⟨m, ⟨hm1, hmM⟩, by simpa [zero_add] using hmEq⟩
    exact not_lt_of_ge hle hω

/-- Under a stationary start law, the singleton mass times the finite sum of first-return tail
probabilities is at most one. -/
private lemma stationaryNoHitWindowBound
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (κ 1) (π : Measure E))
    (y : E) (M : ℕ) :
    ((π : Measure E) ({y} : Set E)) *
      (Finset.sum (Finset.range (M + 1))
        (fun k ↦ (P y : Measure Ω) (noHitHorizon X y 0 k))) ≤ 1 := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let μ : Measure Ω := ((Kernel.ofFunOfCountable fun z ↦ (P z : Measure Ω)) ∘ₘ (π : Measure E))
  let W : ℕ → Set Ω := fun k ↦ {ω | X k ω = y} ∩ noHitHorizon X y k (M - k)
  let U : Set Ω := ⋃ k ∈ Finset.range (M + 1), W k
  have hμ_univ : μ Set.univ = 1 := by
    -- Integrate the total mass of each starting law against the stationary probability measure.
    change ((Kernel.ofFunOfCountable fun z ↦ (P z : Measure Ω)) ∘ₘ
      (π : Measure E)) Set.univ = 1
    rw [Measure.bind_kernel_apply _ _ MeasurableSet.univ]
    change (∫⁻ z, (P z : Measure Ω) Set.univ ∂(π : Measure E)) = 1
    simp
  have hW_meas : ∀ k ∈ Finset.range (M + 1), MeasurableSet (W k) := by
    intro k hk
    have hstate : MeasurableSet {ω | X k ω = y} := by
      simpa [Set.preimage] using
        (hReal.measurable_process k) (MeasurableSet.singleton y)
    exact hstate.inter
      (measurableSet_noHitHorizon (κ := κ) (P := P) (X := X) y k (M - k))
  have hW_disj : (↑(Finset.range (M + 1)) : Set ℕ).PairwiseDisjoint W := by
    intro i hi j hj hij
    refine Set.disjoint_left.2 ?_
    intro ω hωi hωj
    rcases hωi with ⟨hXi, hNoHit_i⟩
    rcases hωj with ⟨hXj, hNoHit_j⟩
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · have hXj_ne : X j ω ≠ y := by
        have hstep :=
          hNoHit_i (j - i)
            (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hij_lt))
            (Nat.sub_le_sub_right (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) i)
        simpa [Nat.add_sub_of_le (Nat.le_of_lt hij_lt)] using hstep
      exact hXj_ne hXj
    · have hXi_ne : X i ω ≠ y := by
        have hstep :=
          hNoHit_j (i - j)
            (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hji_lt))
            (Nat.sub_le_sub_right (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) j)
        simpa [Nat.add_sub_of_le (Nat.le_of_lt hji_lt)] using hstep
      exact hXi_ne hXi
  have hWindowMass :
      ∀ k ∈ Finset.range (M + 1),
        μ (W k) =
          ((π : Measure E) ({y} : Set E)) *
            (P y : Measure Ω) (noHitHorizon X y 0 (M - k)) := by
    intro k hk
    let A : Set Ω := {ω | X k ω = y}
    have hA_meas : MeasurableSet[generatedFiltrationSpace X k] A := by
      have hXk : Measurable[generatedFiltrationSpace X k] (X k) :=
        Measurable.of_comap_le (le_iSup_of_le k (le_iSup_of_le (le_refl k) le_rfl))
      change MeasurableSet[generatedFiltrationSpace X k] (X k ⁻¹' ({y} : Set E))
      exact hXk (measurableSet_singleton y)
    have hA_sub : A ⊆ {ω | X k ω = y} := by
      intro ω hω
      exact hω
    have hstateMass :
        ∀ z : E, (P z : Measure Ω) A = (κ k) z ({y} : Set E) := by
      intro z
      have hpreimage : A = X k ⁻¹' ({y} : Set E) := by
        ext ω
        simp [A]
      rw [hpreimage, ← Measure.map_apply (hReal.measurable_process k) (MeasurableSet.singleton y)]
      simpa using congrArg (fun ν : Measure E ↦ ν ({y} : Set E)) (hReal.transition_eq z k)
    have hπk : Kernel.Invariant (κ k) (π : Measure E) :=
      IsMarkovSemigroup.invariant_nat hReal.semigroup hπ k
    have hcomp_eq :
        ((κ k) ∘ₘ (π : Measure E)) ({y} : Set E) = (π : Measure E) ({y} : Set E) := by
      simpa using congrArg (fun ν : Measure E ↦ ν ({y} : Set E)) hπk.def
    have hcomp_sum :
        ((κ k) ∘ₘ (π : Measure E)) ({y} : Set E) =
          ∑' z : E, (π : Measure E) ({z} : Set E) * (κ k) z ({y} : Set E) := by
      rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (MeasurableSet.singleton y)]
      refine tsum_congr fun z ↦ ?_
      rw [Measure.smul_apply]
      rfl
    -- Proof comment: expand the stationary mixture only for a single window, factor the no-hit
    -- part through the Markov property, and then collapse the remaining start-state sum by
    -- stationarity of the time-`k` marginal.
    simp only [μ, Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (hW_meas k hk)]
    calc
      ∑' z : E, (π : Measure E) ({z} : Set E) * (P z : Measure Ω) (W k)
        = ∑' z : E,
            (P y : Measure Ω) (noHitHorizon X y 0 (M - k)) *
              ((π : Measure E) ({z} : Set E) * (P z : Measure Ω) A) := by
              refine tsum_congr fun z ↦ ?_
              have hz :
                  (P z : Measure Ω) (W k) =
                    (P y : Measure Ω) (noHitHorizon X y 0 (M - k)) *
                      (P z : Measure Ω) A := by
                simpa [W, A, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
                  measure_inter_prefix_noHitHorizon_eq_mul
                    (κ := κ) (P := P) (X := X)
                    (x := z) (y := y) (A := A) (n := k) (M := M - k) hA_meas hA_sub
              rw [hz]
              ac_rfl
      _ = (P y : Measure Ω) (noHitHorizon X y 0 (M - k)) *
            ∑' z : E, (π : Measure E) ({z} : Set E) * (P z : Measure Ω) A := by
            rw [ENNReal.tsum_mul_left]
      _ = (P y : Measure Ω) (noHitHorizon X y 0 (M - k)) *
            ((π : Measure E) ({y} : Set E)) := by
            congr 1
            calc
              ∑' z : E, (π : Measure E) ({z} : Set E) * (P z : Measure Ω) A
                = ∑' z : E, (π : Measure E) ({z} : Set E) * (κ k) z ({y} : Set E) := by
                    refine tsum_congr fun z ↦ ?_
                    rw [hstateMass z]
              _ = ((κ k) ∘ₘ (π : Measure E)) ({y} : Set E) := by
                    symm
                    exact hcomp_sum
              _ = (π : Measure E) ({y} : Set E) := hcomp_eq
      _ = ((π : Measure E) ({y} : Set E)) *
            (P y : Measure Ω) (noHitHorizon X y 0 (M - k)) := by
            rw [mul_comm]
  have hsum_union :
      Finset.sum (Finset.range (M + 1)) (fun k ↦ μ (W k)) = μ U := by
    symm
    simpa [U] using MeasureTheory.measure_biUnion_finset hW_disj hW_meas
  have hsum_le_one : Finset.sum (Finset.range (M + 1)) (fun k ↦ μ (W k)) ≤ 1 := by
    -- Proof comment: the windows are pairwise disjoint and their union sits inside `Set.univ`,
    -- so the summed window mass is at most the total mass of the stationary mixture.
    calc
      Finset.sum (Finset.range (M + 1)) (fun k ↦ μ (W k)) = μ U := hsum_union
      _ ≤ μ Set.univ := by
        exact measure_mono (by intro ω hω; simp)
      _ = 1 := hμ_univ
  -- Proof comment: rewrite the finite window sum through the slice-mass formula and then use the
  -- standard reflection identity on `Finset.range (M + 1)` to normalize `M - k` back to `k`.
  calc
    ((π : Measure E) ({y} : Set E)) *
        (Finset.sum (Finset.range (M + 1))
          (fun k ↦ (P y : Measure Ω) (noHitHorizon X y 0 k)))
      = Finset.sum (Finset.range (M + 1)) (fun k ↦ μ (W k)) := by
          calc
            ((π : Measure E) ({y} : Set E)) *
                (Finset.sum (Finset.range (M + 1))
                  (fun k ↦ (P y : Measure Ω) (noHitHorizon X y 0 k)))
              =
                ((π : Measure E) ({y} : Set E)) *
                  (Finset.sum (Finset.range (M + 1))
                    (fun k ↦ (P y : Measure Ω) (noHitHorizon X y 0 (M - k)))) := by
                      congr 1
                      simpa using
                        (Finset.sum_range_reflect
                          (fun k ↦ (P y : Measure Ω) (noHitHorizon X y 0 k)) (M + 1)).symm
            _ = Finset.sum (Finset.range (M + 1))
                  (fun k ↦
                    ((π : Measure E) ({y} : Set E)) *
                      (P y : Measure Ω) (noHitHorizon X y 0 (M - k))) := by
                  rw [Finset.mul_sum]
            _ = Finset.sum (Finset.range (M + 1)) (fun k ↦ μ (W k)) := by
                  refine Finset.sum_congr rfl ?_
                  intro k hk
                  symm
                  exact hWindowMass k hk
    _ ≤ 1 := hsum_le_one

/-- For an invariant probability measure `π` of a realized Markov chain on a countable discrete
state space, the mass `π {y}` times the expected first positive return time to `y` is at most one. -/
lemma invariantSingletonMass_mul_expectedFirstReturnTime_le_one
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (κ 1) (π : Measure E)) :
    ((π : Measure E) ({y} : Set E)) * expectedFirstReturnTime P X y ≤ 1 := by
  -- Proof comment: first prove the finite-window bound under the stationary path mixture, then
  -- rewrite the expected return time as the `tsum` of those no-hit tails and pass to the `iSup`.
  rw [expectedFirstReturnTime_eq_tsum_tailProbabilities (P := P) (X := X) (κ := κ) y,
    ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  cases n with
  | zero =>
      simp
  | succ M =>
      simpa [noHitHorizon_zero_eq_firstReturnTail (X := X) y] using
        stationaryNoHitWindowBound (κ := κ) (P := P) (X := X) hπ y M

/-- A state charged by a one-step invariant probability measure is positive recurrent in a
realized Markov chain on a countable discrete state space. -/
lemma posRecurrent_of_invariantMass_pos
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (κ 1) (π : Measure E))
    (hπy : 0 < (π : Measure E) ({y} : Set E)) :
    IsPositiveRecurrentState P X y := by
  -- Proof comment: the stationary Kac inequality controls the expected first return time of
  -- `y` by the reciprocal of the positive singleton mass `π {y}`.
  have hmul_le :
      ((π : Measure E) ({y} : Set E)) * expectedFirstReturnTime P X y ≤ 1 :=
    invariantSingletonMass_mul_expectedFirstReturnTime_le_one
      (κ := κ) (P := P) (X := X) (y := y) hπ
  -- Proof comment: if the expected first return time were infinite, the positive singleton mass
  -- would force the left-hand side to be `⊤`, contradicting the bound by `1`.
  by_contra hnot
  have htop : expectedFirstReturnTime P X y = ⊤ := by
    exact le_antisymm le_top (not_lt.mp hnot)
  have hprod_top :
      ((π : Measure E) ({y} : Set E)) * expectedFirstReturnTime P X y = ⊤ := by
    rw [htop]
    simp [hπy.ne']
  have : (⊤ : ℝ≥0∞) ≤ 1 := by
    simp [hprod_top] at hmul_le
  simp at this

include κ in
/-- In a realized Markov chain on a countable discrete state space, a state `y` is positive
recurrent if some positive recurrent state `x` reaches `y` with positive probability after time zero. -/
theorem posRecurrent_of_everHits_pos
    (hx : IsPositiveRecurrentState P X x) (hxy : 0 < everHitsProbability P X x y) :
    IsPositiveRecurrentState P X y := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  obtain ⟨π, hπinv, hπx⟩ := existsInvariantDistribution_of_posRecurrent (κ := κ) x hx
  have hstep := existsPosStepMass_of_everHitsProbability_pos (κ := κ) hxy
  have hπy := singletonMass_pos_of_invariant_of_posStepMass hReal.semigroup hπinv hπx hstep
  exact posRecurrent_of_invariantMass_pos hπinv hπy

end

/-- In a Markov-process realization, the return-cycle occupation measure gives its
reference state singleton mass one, contributed entirely by time zero. -/
theorem returnCycleOccupationMeasure_apply_singleton_self
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization κ P X] (x : E) :
    returnCycleOccupationMeasure P X x {x} = 1 := by
  rw [returnCycleOccupationMeasure_apply_singleton]
  exact returnCycleOccupationMass_self_eq_one (κ := κ) x

/-- On a countable discrete state space, the normalized return-cycle law at a positive
recurrent state `x` assigns mass `1 / 𝔼_x[τ_x^1]` to `{x}`. -/
theorem positiveRecurrentInvariantDistribution_apply_singleton_self
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization κ P X] [Countable E]
    (x : E) (hx : IsPositiveRecurrentState P X x) :
    (positiveRecurrentInvariantDistribution (κ := κ) x hx {x} : ℝ≥0∞) =
      1 / expectedFirstReturnTime P X x := by
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    coe_positiveRecurrentInvariantDistribution, Measure.smul_apply,
    returnCycleOccupationMeasure_apply_singleton_self (κ := κ), smul_eq_mul, mul_one, one_div]

section

variable {κ : Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X]

omit [DiscreteMeasurableSpace E] in
/-- On a countable space with measurable singletons, a nonzero measure puts strictly
positive mass on at least one singleton. -/
private lemma existsPositiveSingletonMassOfNeZero [Countable E]
    [MeasurableSingletonClass E] {π : Measure E}
    (hπ_ne : π ≠ 0) :
    ∃ x : E, 0 < π ({x} : Set E) := by
  classical
  by_contra hnone
  have hzero : π = 0 := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    have hx_not_pos : ¬ 0 < π ({x} : Set E) := by
      intro hx
      exact hnone ⟨x, hx⟩
    exact le_antisymm (le_of_not_gt hx_not_pos) bot_le
  exact hπ_ne hzero

/-- The weighted start law attached to the singleton masses of `π`
starts from `z` with weight `π ({z})`. -/
private def weightedStartLaw (π : Measure E) : Measure Ω :=
  Measure.sum fun z : E ↦ π ({z} : Set E) • (P z : Measure Ω)

include κ P X in
/-- The weighted start law evaluates the time-`n` state event by the
singleton mass of the invariant measure. -/
private lemma weightedStartLaw_apply_stateEvent [Countable E] {π : Measure E}
    (hπ : Kernel.Invariant κ π)
    (n : ℕ) (y : E) :
    weightedStartLaw (P := P) (π := π) {ω | X n ω = y} = π ({y} : Set E) := by
  classical
  have hStateMeas : MeasurableSet {ω | X n ω = y} := by
    simpa [Set.preimage] using
      (hReal.measurable_process n) (MeasurableSet.singleton y)
  rw [weightedStartLaw, Measure.sum_apply _ hStateMeas]
  symm
  calc
    π ({y} : Set E) =
        ∑' z : E, π ({z} : Set E) * ((κ ^ n) z ({y} : Set E)) :=
      hπ.apply_singleton_eq_tsum_pow n y
    _ = ∑' z : E, π ({z} : Set E) * (P z : Measure Ω) {ω | X n ω = y} := by
          refine tsum_congr fun z ↦ ?_
          have hz :
              (P z : Measure Ω) {ω | X n ω = y} =
                ((κ ^ n) z) ({y} : Set E) := by
            have hpreimage : {ω | X n ω = y} = X n ⁻¹' ({y} : Set E) := by
              ext ω
              simp
            rw [hpreimage]
            rw [← Measure.map_apply (hReal.measurable_process n) (MeasurableSet.singleton y)]
            rw [hReal.transition_eq z n]
          simp [hz]

include κ P X in
/-- The weighted start law evaluates a start-state event by keeping
only the `x`-row of the weighted sum. -/
private lemma weightedStartLaw_apply_startState_beforeReturn [Countable E] {π : Measure E}
    (x y : E) (k : ℕ) :
    weightedStartLaw (P := P) (π := π)
      {ω | X 0 ω = x ∧ X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} =
        π ({x} : Set E) *
          (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  classical
  let A : Set Ω := {ω | X 0 ω = x ∧ X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}
  let B : Set Ω := {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}
  have hState0_meas : MeasurableSet {ω | X 0 ω = x} := by
    simpa [Set.preimage] using
      (hReal.measurable_process 0) (MeasurableSet.singleton x)
  have hTail_meas : MeasurableSet {ω | (k : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
    measurableSet_firstReturnTimeTail (κ := fun n ↦ κ ^ n)
      (P := P) (X := X) x k
  have hB_meas : MeasurableSet B := by
    have hStateK : MeasurableSet {ω | X k ω = y} := by
      simpa [Set.preimage] using
        (hReal.measurable_process k) (MeasurableSet.singleton y)
    exact hStateK.inter hTail_meas
  have hA_eq : A = {ω | X 0 ω = x} ∩ B := by
    ext ω
    simp [A, B, and_left_comm]
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact hState0_meas.inter hB_meas
  rw [weightedStartLaw, Measure.sum_apply _ hA_meas]
  simp_rw [Measure.smul_apply]
  have hPx_stateNe_zero : (P x : Measure Ω) {ω | X 0 ω ≠ x} = 0 := by
    have hpreimage : {ω | X 0 ω ≠ x} = X 0 ⁻¹' ({x} : Set E)ᶜ := by
      ext ω
      simp
    rw [hpreimage, ← Measure.map_apply (hReal.measurable_process 0) (MeasurableSet.singleton x).compl]
    rw [hReal.initial_eq x]
    simp
  have hAx : (P x : Measure Ω) A = (P x : Measure Ω) B := by
    have hDecomp : B = A ∪ (B ∩ {ω | X 0 ω ≠ x}) := by
      ext ω
      by_cases hω : X 0 ω = x <;> simp [A, B, hω]
    have hDisj : Disjoint A (B ∩ {ω | X 0 ω ≠ x}) := by
      refine Set.disjoint_left.2 ?_
      intro ω hωA hωB
      exact hωB.2 hωA.1
    have hRest_zero : (P x : Measure Ω) (B ∩ {ω | X 0 ω ≠ x}) = 0 := by
      exact measure_mono_null Set.inter_subset_right hPx_stateNe_zero
    calc
      (P x : Measure Ω) A = (P x : Measure Ω) A + 0 := by simp
      _ = (P x : Measure Ω) A + (P x : Measure Ω) (B ∩ {ω | X 0 ω ≠ x}) := by
            rw [hRest_zero]
      _ = (P x : Measure Ω) (A ∪ (B ∩ {ω | X 0 ω ≠ x})) := by
            rw [measure_union hDisj (hB_meas.inter hState0_meas.compl)]
      _ = (P x : Measure Ω) B := by
            simpa using congrArg (fun s : Set Ω ↦ (P x : Measure Ω) s) hDecomp.symm
  have hz_zero : ∀ z : E, z ≠ x → (P z : Measure Ω) A = 0 := by
    intro z hzx
    have hStateZero : (P z : Measure Ω) {ω | X 0 ω = x} = 0 := by
      have hpreimage : {ω | X 0 ω = x} = X 0 ⁻¹' ({x} : Set E) := by
        ext ω
        simp
      rw [hpreimage, ← Measure.map_apply (hReal.measurable_process 0) (MeasurableSet.singleton x)]
      rw [hReal.initial_eq z]
      simp [hzx]
    have hA_sub : A ⊆ {ω | X 0 ω = x} := by
      intro ω hω
      exact hω.1
    exact le_antisymm
      (le_trans (measure_mono hA_sub) (by simp [hStateZero]))
      bot_le
  -- Proof comment: the event already forces `X 0 = x`, so every row except the `x`-row vanishes.
  calc
    ∑' z : E, π ({z} : Set E) * (P z : Measure Ω) A
        = π ({x} : Set E) * (P x : Measure Ω) A := by
            refine tsum_eq_single x ?_
            intro z hzx
            simp [hz_zero z hzx]
    _ = π ({x} : Set E) * (P x : Measure Ω) B := by rw [hAx]

/-- Paths that start away from `x` and are at `y` at time `n`, strictly before the first
positive visit to `x`. -/
private def offDiagFirstReturnRemainder (x y : E) (n : ℕ) : Set Ω :=
  {ω | X 0 ω ≠ x ∧ X n ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω}

include κ P X in
/-- The off-diagonal remainder event is measurable. -/
private lemma measurableSet_offDiagFirstReturnRemainder
    (x y : E) (n : ℕ) :
    MeasurableSet (offDiagFirstReturnRemainder (X := X) x y n) := by
  have hState0 : MeasurableSet {ω | X 0 ω ≠ x} := by
    have hEq : {ω | X 0 ω ≠ x} = {ω | X 0 ω = x}ᶜ := by
      ext ω
      simp
    rw [hEq]
    exact ((hReal.measurable_process 0) (MeasurableSet.singleton x)).compl
  have hStateN : MeasurableSet {ω | X n ω = y} := by
    simpa [Set.preimage] using
      (hReal.measurable_process n) (MeasurableSet.singleton y)
  have hTail : MeasurableSet {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
    measurableSet_firstReturnTimeTail (κ := fun k ↦ κ ^ k)
      (P := P) (X := X) x n
  -- Proof comment: the remainder event is the intersection of one time-zero event, one time-`n`
  -- event, and the first-return tail event.
  exact hState0.inter (hStateN.inter hTail)

/-- The off-diagonal remainder event is already measurable with
respect to the time-`n` history filtration. -/
private lemma measurableSet_offDiagFirstReturnRemainderInFiltration
    (x y : E) (n : ℕ) :
    MeasurableSet[generatedFiltrationSpace X n]
      (offDiagFirstReturnRemainder (X := X) x y n) := by
  have hX0_meas :
      Measurable[generatedFiltrationSpace X n] (X 0) := by
    refine Measurable.of_comap_le ?_
    exact le_iSup_of_le 0 <| le_iSup_of_le (Nat.zero_le n) le_rfl
  have hXn_meas :
      Measurable[generatedFiltrationSpace X n] (X n) := by
    refine Measurable.of_comap_le ?_
    exact le_iSup_of_le n <| le_iSup_of_le le_rfl le_rfl
  have hState0 : MeasurableSet[generatedFiltrationSpace X n] {ω | X 0 ω ≠ x} := by
    have hEq : {ω | X 0 ω ≠ x} = X 0 ⁻¹' ({x} : Set E)ᶜ := by
      ext ω
      simp
    rw [hEq]
    exact (hX0_meas (MeasurableSet.singleton x)).compl
  have hStateN : MeasurableSet[generatedFiltrationSpace X n] {ω | X n ω = y} := by
    simpa [Set.preimage] using hXn_meas (MeasurableSet.singleton y)
  have hTail := measurableSet_firstReturnTimeTailInFiltration (X := X) x n
  -- Proof comment: the same three ingredients as in the ambient measurability proof all live in
  -- the time-`n` filtration.
  exact hState0.inter (hStateN.inter hTail)

include κ P X in
/-- A filtration-measurable event that already pins down the state at
time `n` factors under the weighted start law through the `m`-step transition mass from that
state. -/
private lemma weightedStartLaw_inter_prefix_stepEvent_eq_mul [Countable E] {π : Measure E}
    {A : Set Ω} {z y : E} {n m : ℕ}
    (hA_meas : MeasurableSet[generatedFiltrationSpace X n] A)
    (hA_sub : A ⊆ {ω | X n ω = z}) :
    weightedStartLaw (P := P) (π := π) (A ∩ {ω | X (n + m) ω = y}) =
      ((κ ^ m) z ({y} : Set E)) *
        weightedStartLaw (P := P) (π := π) A := by
  classical
  have hA_measAmbient : MeasurableSet A := by
    exact (generatedFiltrationSpace_le_ambient X hReal.measurable_process n) _ hA_meas
  have hStep_meas : MeasurableSet {ω | X (n + m) ω = y} := by
    simpa [Set.preimage] using
      (hReal.measurable_process (n + m)) (MeasurableSet.singleton y)
  -- Proof comment: factor each start-state row through the fixed state `z`, then pull the common
  -- transition mass out of the countable weighted sum.
  calc
    weightedStartLaw (P := P) (π := π) (A ∩ {ω | X (n + m) ω = y})
        = ∑' s : E, π ({s} : Set E) * (P s : Measure Ω) (A ∩ {ω | X (n + m) ω = y}) := by
            rw [weightedStartLaw, Measure.sum_apply _ (hA_measAmbient.inter hStep_meas)]
            simp [Measure.smul_apply, smul_eq_mul]
    _ = ∑' s : E, π ({s} : Set E) *
          (((κ ^ m) z ({y} : Set E)) * (P s : Measure Ω) A) := by
            refine tsum_congr fun s ↦ ?_
            rw [measure_inter_futureState_eq_mul
              (κ := fun i ↦ κ ^ i) (P := P) (X := X) (x := s) (y := z) (z := y)
              (n := n) (m := m) hA_meas hA_sub]
    _ = ∑' s : E, ((κ ^ m) z ({y} : Set E)) *
          (π ({s} : Set E) * (P s : Measure Ω) A) := by
            refine tsum_congr fun s ↦ ?_
            simp [mul_left_comm, mul_comm]
    _ = ((κ ^ m) z ({y} : Set E)) *
          ∑' s : E, π ({s} : Set E) * (P s : Measure Ω) A := by
            rw [ENNReal.tsum_mul_left]
    _ = ((κ ^ m) z ({y} : Set E)) *
          weightedStartLaw (P := P) (π := π) A := by
            rw [weightedStartLaw, Measure.sum_apply _ hA_measAmbient]
            simp [Measure.smul_apply, smul_eq_mul]

include κ P X in
/-- The weighted start law sees the one-step `x → y` contribution as
exactly the first before-return excursion term. -/
private lemma weightedStartLaw_startStep_offDiag [Countable E] {π : Measure E}
    {x y : E} (hyx : y ≠ x) :
    π ({x} : Set E) * ((κ ^ 1) x ({y} : Set E)) =
      weightedStartLaw (P := P) (π := π)
        {ω | X 0 ω = x ∧ X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} := by
  have hStateOne :
      (P x : Measure Ω) {ω | X 1 ω = y} =
        ((κ ^ 1) x) ({y} : Set E) := by
    have hpreimage : {ω | X 1 ω = y} = X 1 ⁻¹' ({y} : Set E) := by
      ext ω
      simp
    rw [hpreimage]
    rw [← Measure.map_apply (hReal.measurable_process 1) (MeasurableSet.singleton y)]
    rw [hReal.transition_eq x 1]
  have hTauPos : ∀ ω : Ω, (0 : ℕ∞) < iteratedEntranceTime X x 1 ω := by
    intro ω
    have hτge1 : (1 : ℕ∞) ≤ iteratedEntranceTime X x 1 ω := by
      have h : (1 : ℕ) ≤ MeasureTheory.hittingAfter X ({x} : Set E) 1 ω := le_hittingAfter ω
      simpa [iteratedEntranceTime_one] using! h
    exact lt_of_lt_of_le (by simp) hτge1
  have hTailZero :
      {ω | X 1 ω = y} = {ω | X 1 ω = y ∧ ((0 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
    ext ω
    constructor
    · intro hω
      exact ⟨hω, hTauPos ω⟩
    · intro hω
      exact hω.1
  -- Proof comment: first rewrite the one-step kernel row as a path event, then upgrade the
  -- tail condition from `0 < τ_x^1` to `1 < τ_x^1` using the off-diagonal hypothesis.
  calc
    π ({x} : Set E) * ((κ ^ 1) x ({y} : Set E))
        = π ({x} : Set E) * (P x : Measure Ω) {ω | X 1 ω = y} := by rw [hStateOne]
    _ = π ({x} : Set E) * (P x : Measure Ω)
          {ω | X 1 ω = y ∧ ((0 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
            rw [← hTailZero]
    _ = π ({x} : Set E) * (P x : Measure Ω)
          {ω | X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} := by
            rw [(congrArg (fun A : Set Ω ↦ (P x : Measure Ω) A)
                (nextStepBeforeReturn_eq_succTail_of_ne (X := X) x y hyx 0))]
    _ = weightedStartLaw (P := P) (π := π)
          {ω | X 0 ω = x ∧ X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} := by
            symm
            simpa using
              weightedStartLaw_apply_startState_beforeReturn
                (κ := κ) (P := P) (X := X) (π := π) x y 1

include κ P X in
/-- Summing the off-diagonal remainder slices over the intermediate
state at time `n` recovers the propagated remainder event at time `n + 1`. -/
private lemma weightedStartLaw_remainderStepSliceSum [Countable E] {π : Measure E}
    {x y : E} (n : ℕ) :
    (∑' z : E,
      weightedStartLaw (P := P) (π := π)
        {ω | X 0 ω ≠ x ∧ X n ω = z ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω = y}) =
      weightedStartLaw (P := P) (π := π)
        {ω | X 0 ω ≠ x ∧ X (n + 1) ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  let A : E → Set Ω := fun z ↦
    {ω | X 0 ω ≠ x ∧ X n ω = z ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω = y}
  have hPairwise : Pairwise fun z₁ z₂ ↦ Disjoint (A z₁) (A z₂) := by
    intro z₁ z₂ hz
    refine Set.disjoint_left.2 ?_
    intro ω hω₁ hω₂
    exact hz (hω₁.2.1.symm.trans hω₂.2.1)
  have hMeas : ∀ z : E, MeasurableSet (A z) := by
    intro z
    have hBase :
        MeasurableSet (offDiagFirstReturnRemainder (X := X) x z n) :=
      measurableSet_offDiagFirstReturnRemainder (κ := κ) (P := P) (X := X) x z n
    have hNext : MeasurableSet {ω | X (n + 1) ω = y} := by
      simpa [Set.preimage] using
        (hReal.measurable_process (n + 1)) (MeasurableSet.singleton y)
    have hEq :
        A z =
          offDiagFirstReturnRemainder (X := X) x z n ∩ {ω | X (n + 1) ω = y} := by
      ext ω
      simp [A, offDiagFirstReturnRemainder, and_left_comm, and_comm]
    rw [hEq]
    exact hBase.inter hNext
  have hUnion :
      (⋃ z : E, A z) =
        {ω | X 0 ω ≠ x ∧ X (n + 1) ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
    ext ω
    constructor
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨z, hz⟩
      exact ⟨hz.1, hz.2.2.2, hz.2.2.1⟩
    · intro hω
      refine Set.mem_iUnion.2 ⟨X n ω, ?_⟩
      exact ⟨hω.1, rfl, hω.2.2, hω.2.1⟩
  -- Proof comment: the time-`n` state slices are pairwise disjoint and cover the propagated
  -- remainder event.
  rw [← hUnion]
  symm
  exact measure_iUnion hPairwise hMeas

include κ P X in
/-- Summing the time-`k` before-return slices over the intermediate
state recovers the time-`k + 1` before-return event. -/
private lemma beforeReturnStepSliceSum_eq [Countable E]
    {x y : E} (k : ℕ) :
    (∑' z : E,
      (P x : Measure Ω)
        {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y}) =
      (P x : Measure Ω) {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  let A : E → Set Ω := fun z ↦
    {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y}
  have hPairwise : Pairwise fun z₁ z₂ ↦ Disjoint (A z₁) (A z₂) := by
    intro z₁ z₂ hz
    refine Set.disjoint_left.2 ?_
    intro ω hω₁ hω₂
    exact hz (hω₁.1.symm.trans hω₂.1)
  have hMeas : ∀ z : E, MeasurableSet (A z) := by
    intro z
    have hXk : MeasurableSet {ω | X k ω = z} := by
      simpa [Set.preimage] using
        (hReal.measurable_process k) (MeasurableSet.singleton z)
    have hTail : MeasurableSet {ω | (k : ℕ∞) < iteratedEntranceTime X x 1 ω} :=
      measurableSet_firstReturnTimeTail (κ := fun n ↦ κ ^ n)
        (P := P) (X := X) x k
    have hNext : MeasurableSet {ω | X (k + 1) ω = y} := by
      simpa [Set.preimage] using
        (hReal.measurable_process (k + 1)) (MeasurableSet.singleton y)
    have hEq :
        A z =
          {ω | X k ω = z} ∩
            ({ω | (k : ℕ∞) < iteratedEntranceTime X x 1 ω} ∩ {ω | X (k + 1) ω = y}) := by
      ext ω
      simp [A]
    rw [hEq]
    exact hXk.inter (hTail.inter hNext)
  have hUnion :
      (⋃ z : E, A z) =
        {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
    ext ω
    constructor
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨z, hz⟩
      exact ⟨hz.2.2, hz.2.1⟩
    · intro hω
      refine Set.mem_iUnion.2 ⟨X k ω, ?_⟩
      exact ⟨rfl, hω.2, hω.1⟩
  -- Proof comment: the state slices at time `k` are pairwise disjoint and cover the target
  -- before-return event.
  rw [← hUnion]
  symm
  exact measure_iUnion hPairwise hMeas

/-- The event `X n = z` together with the first-return tail is
already measurable in the time-`n` filtration. -/
private lemma measurableSet_beforeReturnStateInFiltration
    (x z : E) (n : ℕ) :
    MeasurableSet[generatedFiltrationSpace X n]
      {ω | X n ω = z ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  have hXn :
      Measurable[generatedFiltrationSpace X n] (X n) := by
    refine Measurable.of_comap_le ?_
    exact le_iSup_of_le n <| le_iSup_of_le le_rfl le_rfl
  have hState : MeasurableSet[generatedFiltrationSpace X n] {ω | X n ω = z} := by
    simpa [Set.preimage] using hXn (MeasurableSet.singleton z)
  have hTail := measurableSet_firstReturnTimeTailInFiltration (X := X) x n
  exact hState.inter hTail

omit [MeasurableSpace Ω] [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- The off-diagonal remainder cannot already be at the reference
state `x` at time `n`. -/
private lemma offDiagFirstReturnRemainder_self_empty
    (x : E) (n : ℕ) :
    offDiagFirstReturnRemainder (X := X) x x n = (∅ : Set Ω) := by
  ext ω
  constructor
  · intro hω
    rcases hω with ⟨hStart, hState, hTail⟩
    by_cases hn : n = 0
    · subst hn
      exact hStart hState
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hle : iteratedEntranceTime X x 1 ω ≤ n :=
        (firstReturnTime_le_iff (X := X) x n ω).2
          ⟨n, ⟨hn_pos, le_rfl⟩, hState⟩
      exact False.elim <| (not_lt_of_ge hle) hTail
  · simp

omit [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- Starting from `x`, the before-return event cannot be back at `x`
at any positive time. -/
private lemma beforeReturnStateMass_self_eq_zero
    (x : E) {k : ℕ} (hk : 0 < k) :
    (P x : Measure Ω) {ω | X k ω = x ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} = 0 := by
  have hEmpty :
      {ω | X k ω = x ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} = (∅ : Set Ω) := by
    ext ω
    constructor
    · intro hω
      have hle : iteratedEntranceTime X x 1 ω ≤ k :=
        (firstReturnTime_le_iff (X := X) x k ω).2
          ⟨k, ⟨hk, le_rfl⟩, hω.1⟩
      exact False.elim <| (not_lt_of_ge hle) hω.2
    · simp
  rw [hEmpty]
  simp

omit [MeasurableSpace Ω] [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- Off the diagonal, the propagated weighted-start remainder event
already forces the stronger tail condition at time `n + 1`. -/
private lemma offDiagRemainderStep_eq_succ
    {x y : E} (hyx : y ≠ x) (n : ℕ) :
    {ω | X 0 ω ≠ x ∧ X (n + 1) ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} =
      offDiagFirstReturnRemainder (X := X) x y (n + 1) := by
  have hslice := nextStepBeforeReturn_eq_succTail_of_ne (X := X) x y hyx n
  have hprop (ω : Ω) := Set.ext_iff.mp hslice ω
  ext ω
  exact and_congr_right fun _ ↦ hprop ω

omit [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- The time-one excursion mass and the successor-shifted masses over `Finset.Icc 1 n`
sum to the excursion mass through time `n + 1` at an off-diagonal state. -/
private lemma sumBeforeReturnShift_eq_IccSucc
    {x y : E} (hyx : y ≠ x) (n : ℕ) :
    (P x : Measure Ω) {ω | X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} +
      Finset.sum (Finset.Icc 1 n)
        (fun k ↦ (P x : Measure Ω) {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) =
      Finset.sum (Finset.Icc 1 (n + 1))
        (fun k ↦ (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
  have hShift :
      Finset.sum (Finset.Icc 1 n)
        (fun k ↦ (P x : Measure Ω) {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) =
      Finset.sum (Finset.Icc 2 (n + 1))
        (fun k ↦ (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
    -- Proof comment: first upgrade each tail event from `k < τ_x^1` to `(k + 1) < τ_x^1`,
    -- then reindex the interval by the successor map.
    calc
      Finset.sum (Finset.Icc 1 n)
          (fun k ↦ (P x : Measure Ω) {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) =
        Finset.sum (Finset.Icc 1 n)
          (fun k ↦ (P x : Measure Ω)
            {ω | X (k + 1) ω = y ∧ (((k + 1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)}) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              exact (congrArg (fun A : Set Ω ↦ (P x : Measure Ω) A)
                (nextStepBeforeReturn_eq_succTail_of_ne (X := X) x y hyx k))
      _ = Finset.sum ((Finset.Icc 1 n).image (fun k : ℕ ↦ k + 1))
          (fun k ↦ (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
            symm
            refine Finset.sum_image ?_
            intro a _ b _ hab
            exact Nat.succ.inj hab
      _ = Finset.sum (Finset.Icc 2 (n + 1))
          (fun k ↦ (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
            have hImage :
                (Finset.Icc 1 n).image (fun k : ℕ ↦ k + 1) = Finset.Icc 2 (n + 1) := by
              ext k
              simp [Finset.mem_Icc]
            rw [hImage]
  -- Proof comment: insert the `k = 1` term back into the shifted tail to recover the full
  -- `Finset.Icc 1 (n + 1)` partial sum.
  calc
    (P x : Measure Ω) {ω | X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} +
        Finset.sum (Finset.Icc 1 n)
          (fun k ↦ (P x : Measure Ω) {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) =
      (P x : Measure Ω) {ω | X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} +
        Finset.sum (Finset.Icc 2 (n + 1))
          (fun k ↦ (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
            rw [hShift]
    _ = Finset.sum (insert 1 (Finset.Icc 2 (n + 1)))
        (fun k ↦ (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
          have hnotin : 1 ∉ Finset.Icc 2 (n + 1) := by
            simp
          rw [Finset.sum_insert hnotin]
    _ = Finset.sum (Finset.Icc 1 (n + 1))
        (fun k ↦ (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
          have hInsert :
              insert 1 (Finset.Icc 2 (n + 1)) = Finset.Icc 1 (n + 1) := by
            ext k
            simp [Finset.mem_Icc]
            omega
          rw [hInsert]

omit [MeasurableSpace Ω] [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- Intersecting the off-diagonal remainder with a next-state event imposes the
next-state equality alongside the three remainder conditions. -/
private lemma offDiagFirstReturnRemainder_stepSlice_eq
    (x z y : E) (n : ℕ) :
    offDiagFirstReturnRemainder (X := X) x z n ∩ {ω | X (n + 1) ω = y} =
      {ω | X 0 ω ≠ x ∧ X n ω = z ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω = y} := by
  -- Proof comment: this is the canonical reassociation of the remainder event with the one-step
  -- state event.
  ext ω
  simp [offDiagFirstReturnRemainder, and_left_comm, and_comm]

omit [MeasurableSpace Ω] [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- Intersecting a before-return state slice with the next-state event imposes both state
equalities and the strict return-time bound. -/
private lemma beforeReturnState_stepSlice_eq
    (x z y : E) (k : ℕ) :
    {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} ∩ {ω | X (k + 1) ω = y} =
      {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y} := by
  -- Proof comment: the before-return slice only needs a single reassociation with the next-step
  -- singleton event.
  ext ω
  simp [and_assoc]

include κ P X in
/-- A time-`k` before-return state slice transports through one more
step to the corresponding canonical step slice. -/
private lemma beforeReturnStepSliceMass_eq
    (x z y : E) (k : ℕ) :
    (P x : Measure Ω) {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} *
      ((κ ^ 1) z ({y} : Set E)) =
        (P x : Measure Ω)
          {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y} := by
  -- Proof comment: first transport the one-step factor through the prefix event, then rewrite
  -- the resulting intersection into the canonical step-slice form.
  calc
    (P x : Measure Ω) {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} *
        ((κ ^ 1) z ({y} : Set E)) =
        ((κ ^ 1) z ({y} : Set E)) *
          (P x : Measure Ω) {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
            rw [mul_comm]
    _ = (P x : Measure Ω)
        ({ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} ∩ {ω | X (k + 1) ω = y}) := by
          symm
          exact measure_inter_futureState_eq_mul
              (κ := fun i ↦ κ ^ i) (P := P) (X := X) (x := x) (y := z) (z := y) (n := k) (m := 1)
            (measurableSet_beforeReturnStateInFiltration (X := X) x z k)
            (by
              intro ω hω
              exact hω.1)
    _ = (P x : Measure Ω)
        {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y} := by
          rw [beforeReturnState_stepSlice_eq (X := X) x z y k]

omit [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- The canonical step slice at time `k` vanishes on the reference
state `x`, because the chain cannot return to `x` before the first positive return time. -/
private lemma beforeReturnSelfStepSliceMass_eq_zero
    (x y : E) {k : ℕ} (hk : 0 < k) :
    (P x : Measure Ω)
      {ω | X k ω = x ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y} = 0 := by
  have hBase :
      (P x : Measure Ω) {ω | X k ω = x ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} = 0 :=
    beforeReturnStateMass_self_eq_zero (P := P) (X := X) x hk
  have hSub :
      {ω | X k ω = x ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y} ⊆
        {ω | X k ω = x ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
    intro ω hω
    exact ⟨hω.1, hω.2.1⟩
  exact le_antisymm
    (le_trans (measure_mono hSub) (by simpa using hBase))
    bot_le

omit [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- The sum over intermediate states of the finite excursion step-slice sums equals the
finite sum of the intermediate-state series. -/
private lemma tsum_beforeReturnStepSlice_comm
    {x y : E} (n : ℕ) :
    (∑' z : E,
      Finset.sum (Finset.Icc 1 n)
        (fun k ↦ (P x : Measure Ω)
          {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y})) =
      Finset.sum (Finset.Icc 1 n)
        (fun k ↦ ∑' z : E,
          (P x : Measure Ω)
            {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y}) := by
  -- Proof comment: rewrite the finite sum as a `tsum` over the finite subtype, swap the two
  -- `tsum`s once, and then return to the `Finset` presentation.
  let stepSlice : E → ℕ → ℝ≥0∞ := fun z k ↦
    (P x : Measure Ω)
      {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y}
  calc
    (∑' z : E,
      Finset.sum (Finset.Icc 1 n)
        (fun k ↦ (P x : Measure Ω)
          {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y})) =
        ∑' z : E, ∑' k : Finset.Icc 1 n, stepSlice z k := by
          refine tsum_congr fun z ↦ ?_
          rw [← Finset.sum_attach, Finset.attach_eq_univ, tsum_fintype]
    _ = ∑' k : Finset.Icc 1 n, ∑' z : E, stepSlice z k := ENNReal.tsum_comm
    _ = Finset.sum (Finset.Icc 1 n)
          (fun k ↦ ∑' z : E,
            (P x : Measure Ω)
              {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y}) := by
            rw [← Finset.sum_attach, Finset.attach_eq_univ, tsum_fintype]

include κ P X in
/-- Propagating the off-diagonal remainder one more step and summing
over the intermediate state yields the next remainder term. -/
private lemma weightedStartLaw_remainderTail_eq [Countable E] {π : Measure E}
    [DecidableEq E]
    {x y : E} (hyx : y ≠ x) (n : ℕ) :
    (∑' z : E, ite (z = x) 0
      (weightedStartLaw (P := P) (π := π)
        (offDiagFirstReturnRemainder (X := X) x z n) *
          ((κ ^ 1) z ({y} : Set E)))) =
      weightedStartLaw (P := P) (π := π)
        (offDiagFirstReturnRemainder (X := X) x y (n + 1)) := by
  classical
  -- Proof comment: first rewrite every summand into the canonical step-slice measure, using the
  -- empty `z = x` slice and the one-step transport lemma off the diagonal.
  calc
    (∑' z : E, ite (z = x) 0
      (weightedStartLaw (P := P) (π := π)
        (offDiagFirstReturnRemainder (X := X) x z n) *
          ((κ ^ 1) z ({y} : Set E)))) =
        ∑' z : E,
          weightedStartLaw (P := P) (π := π)
            {ω | X 0 ω ≠ x ∧ X n ω = z ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (n + 1) ω = y} := by
              refine tsum_congr fun z ↦ ?_
              by_cases hzx : z = x
              · subst z
                have hZero :
                    weightedStartLaw (P := P) (π := π)
                      {ω | X 0 ω ≠ x ∧ X n ω = x ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧
                        X (n + 1) ω = y} = 0 := by
                  rw [← offDiagFirstReturnRemainder_stepSlice_eq
                    (X := X) x x y n,
                    offDiagFirstReturnRemainder_self_empty (X := X) x n]
                  simp
                simp [hZero]
              · calc
                  ite (z = x) 0
                      (weightedStartLaw (P := P) (π := π)
                        (offDiagFirstReturnRemainder (X := X) x z n) *
                          ((κ ^ 1) z ({y} : Set E))) =
                      weightedStartLaw (P := P) (π := π)
                        (offDiagFirstReturnRemainder (X := X) x z n) *
                          ((κ ^ 1) z ({y} : Set E)) := by
                            simp [hzx]
                  _ = ((κ ^ 1) z ({y} : Set E)) *
                      weightedStartLaw (P := P) (π := π)
                        (offDiagFirstReturnRemainder (X := X) x z n) := by
                          rw [mul_comm]
                  _ = weightedStartLaw (P := P) (π := π)
                      (offDiagFirstReturnRemainder (X := X) x z n ∩
                        {ω | X (n + 1) ω = y}) := by
                          symm
                          exact weightedStartLaw_inter_prefix_stepEvent_eq_mul
                            (κ := κ) (P := P) (X := X) (π := π)
                            (A := offDiagFirstReturnRemainder (X := X) x z n)
                            (z := z) (y := y) (n := n) (m := 1)
                            (measurableSet_offDiagFirstReturnRemainderInFiltration
                              (X := X) x z n)
                            (by
                              intro ω hω
                              exact hω.2.1)
                  _ = weightedStartLaw (P := P) (π := π)
                      {ω | X 0 ω ≠ x ∧ X n ω = z ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω ∧
                        X (n + 1) ω = y} := by
                          rw [offDiagFirstReturnRemainder_stepSlice_eq
                            (X := X) x z y n]
    _ = weightedStartLaw (P := P) (π := π)
          {ω | X 0 ω ≠ x ∧ X (n + 1) ω = y ∧ (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
            simpa using
              weightedStartLaw_remainderStepSliceSum
                (κ := κ) (P := P) (X := X) (π := π) (x := x) (y := y) n
    _ = weightedStartLaw (P := P) (π := π)
          (offDiagFirstReturnRemainder (X := X) x y (n + 1)) := by
            rw [offDiagRemainderStep_eq_succ (X := X) hyx n]

include κ P X in
/-- Propagating the finite before-return excursion partial sums one
step forward and summing over the intermediate state yields the shifted excursion tail. -/
private lemma beforeReturnExcursionTail_eq [Countable E] {π : Measure E}
    [DecidableEq E]
    {x y : E} (n : ℕ) :
    (∑' z : E, ite (z = x) 0
      ((π ({x} : Set E) *
        Finset.sum (Finset.Icc 1 n)
          (fun k ↦ (P x : Measure Ω)
            {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω})) *
          ((κ ^ 1) z ({y} : Set E)))) =
      π ({x} : Set E) *
        Finset.sum (Finset.Icc 1 n)
          (fun k ↦ (P x : Measure Ω)
            {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
  classical
  -- Proof comment: rewrite each `z`-summand into a finite sum of canonical step slices, kill the
  -- `z = x` branch via the self-return zero lemma, and only then commute the finite sum with
  -- the outer `tsum`.
  calc
    (∑' z : E, ite (z = x) 0
      ((π ({x} : Set E) *
        Finset.sum (Finset.Icc 1 n)
          (fun k ↦ (P x : Measure Ω)
            {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω})) *
          ((κ ^ 1) z ({y} : Set E)))) =
        ∑' z : E, π ({x} : Set E) *
          Finset.sum (Finset.Icc 1 n)
            (fun k ↦ (P x : Measure Ω)
              {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y}) := by
              refine tsum_congr fun z ↦ ?_
              by_cases hzx : z = x
              · subst z
                have hSumZero :
                    Finset.sum (Finset.Icc 1 n)
                      (fun k ↦ (P x : Measure Ω)
                        {ω | X k ω = x ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y}) = 0 := by
                  refine Finset.sum_eq_zero ?_
                  intro k hk
                  exact beforeReturnSelfStepSliceMass_eq_zero
                    (P := P) (X := X) x y ((Finset.mem_Icc.mp hk).1)
                simp [hSumZero]
              · calc
                  ite (z = x) 0
                      ((π ({x} : Set E) *
                        Finset.sum (Finset.Icc 1 n)
                          (fun k ↦ (P x : Measure Ω)
                            {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω})) *
                        ((κ ^ 1) z ({y} : Set E))) =
                      (π ({x} : Set E) *
                        Finset.sum (Finset.Icc 1 n)
                          (fun k ↦ (P x : Measure Ω)
                            {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω})) *
                        ((κ ^ 1) z ({y} : Set E)) := by
                          simp [hzx]
                  _ = π ({x} : Set E) *
                      (Finset.sum (Finset.Icc 1 n)
                        (fun k ↦ (P x : Measure Ω)
                          {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) *
                            ((κ ^ 1) z ({y} : Set E))) := by
                              rw [mul_assoc, Finset.sum_mul]
                  _ = π ({x} : Set E) *
                      Finset.sum (Finset.Icc 1 n)
                        (fun k ↦ (P x : Measure Ω)
                          {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧
                            X (k + 1) ω = y}) := by
                              have hStepSlices :
                                  (Finset.sum (Finset.Icc 1 n)
                                    (fun k ↦ (P x : Measure Ω)
                                      {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω})) *
                                        ((κ ^ 1) z ({y} : Set E)) =
                                    Finset.sum (Finset.Icc 1 n)
                                      (fun k ↦ (P x : Measure Ω)
                                        {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧
                                          X (k + 1) ω = y}) := by
                                    rw [Finset.sum_mul]
                                    refine Finset.sum_congr rfl ?_
                                    intro k hk
                                    exact beforeReturnStepSliceMass_eq
                                      (κ := κ) (P := P) (X := X) x z y k
                              exact congrArg (fun t : ℝ≥0∞ ↦ π ({x} : Set E) * t) hStepSlices
    _ = π ({x} : Set E) *
          (∑' z : E,
            Finset.sum (Finset.Icc 1 n)
              (fun k ↦ (P x : Measure Ω)
                {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y})) := by
            rw [ENNReal.tsum_mul_left]
    _ = π ({x} : Set E) *
          Finset.sum (Finset.Icc 1 n)
            (fun k ↦ ∑' z : E,
              (P x : Measure Ω)
                {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω ∧ X (k + 1) ω = y}) := by
            rw [tsum_beforeReturnStepSlice_comm (P := P) (X := X) (x := x) (y := y) n]
    _ = π ({x} : Set E) *
          Finset.sum (Finset.Icc 1 n)
            (fun k ↦ (P x : Measure Ω)
              {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
            refine congrArg (fun t : ℝ≥0∞ ↦ π ({x} : Set E) * t) ?_
            refine Finset.sum_congr rfl ?_
            intro k hk
            simpa using
              beforeReturnStepSliceSum_eq (κ := κ) (P := P) (X := X) (x := x) (y := y) k

include κ P X in
/-- The invariant singleton mass at an off-diagonal state equals the weighted-start remainder
plus the finite before-return excursion sum scaled by the reference-state mass. -/
private lemma weightedStartLaw_offDiag_firstReturnDecomposition [Countable E] {π : Measure E}
    (hπ : Kernel.Invariant κ π)
    {x y : E} (hyx : y ≠ x) (n : ℕ) :
    π ({y} : Set E) =
      weightedStartLaw (P := P) (π := π) (offDiagFirstReturnRemainder (X := X) x y n) +
        π ({x} : Set E) *
          Finset.sum (Finset.Icc 1 n)
            (fun k ↦ (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
  classical
  induction n generalizing y with
  | zero =>
      have hTauPos : ∀ ω : Ω, (0 : ℕ∞) < iteratedEntranceTime X x 1 ω := by
        intro ω
        have hτge1 : (1 : ℕ∞) ≤ iteratedEntranceTime X x 1 ω := by
          have h : (1 : ℕ) ≤ MeasureTheory.hittingAfter X ({x} : Set E) 1 ω := le_hittingAfter ω
          simpa [iteratedEntranceTime_one] using! h
        exact lt_of_lt_of_le (by simp) hτge1
      have hRem0 :
          offDiagFirstReturnRemainder (X := X) x y 0 = {ω | X 0 ω = y} := by
        ext ω
        constructor
        · intro hω
          exact hω.2.1
        · intro hω
          refine ⟨?_, hω, hTauPos ω⟩
          intro hxω
          exact hyx (hω.symm.trans hxω)
      -- Proof comment: at time `0`, the remainder event is just the singleton state event, and
      -- the excursion sum is empty.
      calc
        π ({y} : Set E) = weightedStartLaw (P := P) (π := π) {ω | X 0 ω = y} := by
          symm
          exact weightedStartLaw_apply_stateEvent (κ := κ) (P := P) (X := X) hπ 0 y
        _ = weightedStartLaw (P := P) (π := π)
              (offDiagFirstReturnRemainder (X := X) x y 0) := by
                rw [hRem0]
        _ = weightedStartLaw (P := P) (π := π)
              (offDiagFirstReturnRemainder (X := X) x y 0) +
            π ({x} : Set E) *
              Finset.sum (Finset.Icc 1 0)
                (fun k ↦ (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
                  simp
  | succ n ih =>
      have hInv1 :
          π ({y} : Set E) =
            π ({x} : Set E) * ((κ ^ 1) x ({y} : Set E)) +
              ∑' z : E, ite (z = x) 0 (π ({z} : Set E) *
                ((κ ^ 1) z ({y} : Set E))) := by
        rw [hπ.apply_singleton_eq_tsum_pow 1 y,
          ENNReal.tsum_eq_add_tsum_ite x]
      have hStart :
          π ({x} : Set E) * ((κ ^ 1) x ({y} : Set E)) =
            π ({x} : Set E) *
              (P x : Measure Ω)
                {ω | X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} := by
        -- Proof comment: the `z = x` branch is the first excursion term of the decomposition.
        calc
          π ({x} : Set E) * ((κ ^ 1) x ({y} : Set E)) =
              weightedStartLaw (P := P) (π := π)
                {ω | X 0 ω = x ∧ X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} := by
                  exact weightedStartLaw_startStep_offDiag
                    (κ := κ) (P := P) (X := X) (π := π) hyx
          _ = π ({x} : Set E) *
                (P x : Measure Ω)
                  {ω | X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} := by
                    simpa using
                      weightedStartLaw_apply_startState_beforeReturn
                        (κ := κ) (P := P) (X := X) (π := π) x y 1
      have hTail :
          (∑' z : E, ite (z = x) 0 (π ({z} : Set E) *
              ((κ ^ 1) z ({y} : Set E)))) =
            weightedStartLaw (P := P) (π := π)
              (offDiagFirstReturnRemainder (X := X) x y (n + 1)) +
              π ({x} : Set E) *
                Finset.sum (Finset.Icc 1 n)
                  (fun k ↦ (P x : Measure Ω)
                    {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
        have hExpand :
            (∑' z : E, ite (z = x) 0 (π ({z} : Set E) *
                ((κ ^ 1) z ({y} : Set E)))) =
              (∑' z : E, ite (z = x) 0
                (weightedStartLaw (P := P) (π := π)
                  (offDiagFirstReturnRemainder (X := X) x z n) *
                    ((κ ^ 1) z ({y} : Set E)))) +
              (∑' z : E, ite (z = x) 0
                ((π ({x} : Set E) *
                  Finset.sum (Finset.Icc 1 n)
                    (fun k ↦ (P x : Measure Ω)
                      {ω | X k ω = z ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω})) *
                    ((κ ^ 1) z ({y} : Set E)))) := by
          rw [← ENNReal.tsum_add]
          refine tsum_congr fun z ↦ ?_
          by_cases hzx : z = x
          · subst z
            simp
          · rw [ite_eq_right hzx, ih hzx, add_mul]
            simp [hzx]
        -- Proof comment: after applying the induction hypothesis to each off-diagonal state,
        -- the remainder slices recombine into the new remainder term and the excursion slices
        -- recombine into the shifted finite before-return sum.
        rw [hExpand,
          weightedStartLaw_remainderTail_eq
            (κ := κ) (P := P) (X := X) (π := π) (x := x) (y := y) hyx n,
          beforeReturnExcursionTail_eq
            (κ := κ) (P := P) (X := X) (π := π) (x := x) (y := y) n]
      -- Proof comment: combine the `z = x` contribution with the shifted excursion tail to
      -- recover the `Finset.Icc 1 (n + 1)` partial sum.
      calc
        π ({y} : Set E) =
            π ({x} : Set E) * ((κ ^ 1) x ({y} : Set E)) +
              ∑' z : E, ite (z = x) 0 (π ({z} : Set E) *
                ((κ ^ 1) z ({y} : Set E))) := hInv1
        _ =
            π ({x} : Set E) *
                (P x : Measure Ω)
                  {ω | X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} +
              (weightedStartLaw (P := P) (π := π)
                (offDiagFirstReturnRemainder (X := X) x y (n + 1)) +
                π ({x} : Set E) *
                  Finset.sum (Finset.Icc 1 n)
                    (fun k ↦ (P x : Measure Ω)
                      {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω})) := by
                rw [hStart, hTail]
        _ =
            weightedStartLaw (P := P) (π := π)
              (offDiagFirstReturnRemainder (X := X) x y (n + 1)) +
                (π ({x} : Set E) *
                  (P x : Measure Ω)
                    {ω | X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} +
                  π ({x} : Set E) *
                    Finset.sum (Finset.Icc 1 n)
                      (fun k ↦ (P x : Measure Ω)
                        {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω})) := by
                          simp [add_left_comm]
        _ =
            weightedStartLaw (P := P) (π := π)
              (offDiagFirstReturnRemainder (X := X) x y (n + 1)) +
                π ({x} : Set E) *
                  ((P x : Measure Ω)
                    {ω | X 1 ω = y ∧ (((1 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω)} +
                    Finset.sum (Finset.Icc 1 n)
                      (fun k ↦ (P x : Measure Ω)
                        {ω | X (k + 1) ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω})) := by
                          rw [← mul_add]
        _ =
            weightedStartLaw (P := P) (π := π)
              (offDiagFirstReturnRemainder (X := X) x y (n + 1)) +
                π ({x} : Set E) *
                  Finset.sum (Finset.Icc 1 (n + 1))
                    (fun k ↦ (P x : Measure Ω)
                      {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
                        rw [sumBeforeReturnShift_eq_IccSucc
                          (P := P) (X := X) (x := x) (y := y) hyx n]

include κ P X in
/-- The time-zero before-return term vanishes away from the
reference state `x`. -/
private lemma beforeReturnStateMassAtZero_eq_zero
    {x y : E} (hyx : y ≠ x) :
    (P x : Measure Ω) {ω | X 0 ω = y ∧ ((0 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω} = 0 := by
  have hxy : x ≠ y := by
    simpa [eq_comm] using hyx
  have hStateZero :
      (P x : Measure Ω) {ω | X 0 ω = y} = 0 := by
    have hpreimage : {ω | X 0 ω = y} = X 0 ⁻¹' ({y} : Set E) := by
      ext ω
      simp
    rw [hpreimage, ← Measure.map_apply (hReal.measurable_process 0) (MeasurableSet.singleton y)]
    rw [hReal.initial_eq x]
    simp [hxy]
  have hSubset :
      {ω | X 0 ω = y ∧ ((0 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω} ⊆ {ω | X 0 ω = y} := by
    intro ω hω
    exact hω.1
  exact le_antisymm
    (by
      calc
        (P x : Measure Ω) {ω | X 0 ω = y ∧ ((0 : ℕ) : ℕ∞) < iteratedEntranceTime X x 1 ω}
            ≤ (P x : Measure Ω) {ω | X 0 ω = y} := measure_mono hSubset
        _ = 0 := hStateZero)
    bot_le

omit [DiscreteMeasurableSpace E] [MeasurableSpace E] in
/-- The excursion sum over a finite range with time zero removed equals the sum from
time one through `n`. -/
private lemma sum_range_beforeReturn_eq_sum_Icc
    {x y : E} (_hyx : y ≠ x) (n : ℕ) :
    Finset.sum (Finset.range (n + 1))
      (fun i ↦ if i = 0 then 0 else
        (P x : Measure Ω) {ω | X i ω = y ∧ (i : ℕ∞) < iteratedEntranceTime X x 1 ω}) =
          Finset.sum (Finset.Icc 1 n)
            (fun i ↦ (P x : Measure Ω) {ω | X i ω = y ∧ (i : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
  let a : ℕ → ℝ≥0∞ :=
    fun i ↦ (P x : Measure Ω) {ω | X i ω = y ∧ (i : ℕ∞) < iteratedEntranceTime X x 1 ω}
  rw [Nat.range_succ_eq_Icc_zero]
  have hIcc :
      Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    symm
    exact Finset.insert_Icc_succ_left_eq_Icc (Nat.zero_le n)
  have hnotin : 0 ∉ Finset.Icc 1 n := by
    simp
  rw [hIcc, Finset.sum_insert hnotin]
  suffices
      ∀ i ∈ Finset.Icc 1 n, (if i = 0 then 0 else a i) = a i by
    simpa using Finset.sum_congr rfl this
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi0 : i ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hi1)
  simp [a, hi0]

include κ P X in
/-- For a realization of the powers of `κ` on a countable discrete state space, an invariant
measure with finite singleton masses dominates the return-cycle occupation measure of a
charged recurrent state, scaled by its singleton mass. -/
lemma returnCycle_mul_le_invariant_singleton [Countable E] {x : E}
    {π : Measure E}
    (hπ : Kernel.Invariant κ π)
    (_hx : IsRecurrentState P X x)
    (_hπ_finite : ∀ z : E, π ({z} : Set E) < ∞)
    (_hπx_pos : 0 < π ({x} : Set E)) :
    ∀ y : E, π ({y} : Set E) ≥ π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E) := by
  intro y
  by_cases hyx : y = x
  · subst y
    -- Proof comment: on the diagonal, the return-cycle occupation measure has singleton mass `1`.
    rw [returnCycleOccupationMeasure_apply_singleton_self (κ := fun n ↦ κ ^ n) (P := P) (X := X) x, mul_one]
  · have hSeries :
        (returnCycleOccupationMeasure P X x) ({y} : Set E) =
          ∑' i : ℕ,
            if i = 0 then 0 else
              (P x : Measure Ω) {ω | X i ω = y ∧ (i : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
      rw [returnCycleOccupationMeasure_apply_singleton, returnCycleOccupationMass]
      refine tsum_congr fun i ↦ ?_
      by_cases hi : i = 0
      · subst hi
        simpa using
          beforeReturnStateMassAtZero_eq_zero (κ := κ) (P := P) (X := X) (x := x) (y := y) hyx
      · simp [hi]
    have hPartial :
        ∀ n : ℕ,
          π ({x} : Set E) *
            Finset.sum (Finset.Icc 1 n)
              (fun k ↦ (P x : Measure Ω) {ω | X k ω = y ∧ (k : ℕ∞) < iteratedEntranceTime X x 1 ω}) ≤
                π ({y} : Set E) := by
      intro n
      -- Proof comment: the finite-horizon decomposition writes `π ({y})` as the partial sum plus a
      -- nonnegative weighted-start remainder term, so each finite partial sum is bounded by
      -- `π ({y})`.
      rw [weightedStartLaw_offDiag_firstReturnDecomposition
        (κ := κ) (P := P) (X := X) (π := π) hπ hyx n]
      exact le_add_of_nonneg_left (zero_le)
    -- Proof comment: compare each finite excursion partial sum against `π ({y})`, then pass to
    -- the supremum representation of the return-cycle series.
    calc
      π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E)
          = π ({x} : Set E) *
              ∑' i : ℕ,
                if i = 0 then 0 else
                  (P x : Measure Ω) {ω | X i ω = y ∧ (i : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
                    rw [hSeries]
      _ = π ({x} : Set E) *
            ⨆ n : ℕ, Finset.sum (Finset.range n)
              (fun i ↦ if i = 0 then 0 else
                (P x : Measure Ω) {ω | X i ω = y ∧ (i : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
              rw [ENNReal.tsum_eq_iSup_nat]
      _ = ⨆ n : ℕ, π ({x} : Set E) *
            Finset.sum (Finset.range n)
              (fun i ↦ if i = 0 then 0 else
                (P x : Measure Ω) {ω | X i ω = y ∧ (i : ℕ∞) < iteratedEntranceTime X x 1 ω}) := by
              rw [ENNReal.mul_iSup]
      _ ≤ π ({y} : Set E) := by
            refine iSup_le fun n ↦ ?_
            cases n with
            | zero =>
                simp
            | succ m =>
                rw [sum_range_beforeReturn_eq_sum_Icc
                  (P := P) (X := X) (x := x) (y := y) hyx m]
                exact hPartial m

include κ P X in
/-- If a scaled return-cycle occupation measure lies below an invariant measure on all
singletons, a strict gap at a state with a positive transition back to the recurrent
reference state contradicts diagonal normalization and finiteness there. -/
private lemma strictGapAgainstReturnCyclePropagatesToReference [Countable E] {x y : E}
    {π : Measure E}
    (hπ : Kernel.Invariant κ π)
    (hx : IsRecurrentState P X x)
    (hπ_finite : ∀ z : E, π ({z} : Set E) < ∞)
    (_hπx_pos : 0 < π ({x} : Set E))
    (hLower :
      ∀ z : E, π ({z} : Set E) ≥ π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({z} : Set E))
    (hgap : π ({y} : Set E) > π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E))
    (hstep : ∃ n : ℕ, 0 < n ∧ 0 < (κ ^ n) y ({x} : Set E)) :
    False := by
  rcases hstep with ⟨n, -, hyx_pos⟩
  have hπ_singleton :
      π ({x} : Set E) =
        ∑' z : E, π ({z} : Set E) * ((κ ^ n) z ({x} : Set E)) :=
    hπ.apply_singleton_eq_tsum_pow n x
  have hμinv :
      Kernel.Invariant κ ((returnCycleOccupationMeasure P X x) : Measure E) := by
    simpa using
      (recurrentState_returnCycleOccupationMeasure_comp_eq
        (κ := fun m ↦ κ ^ m) (P := P) (X := X) hx)
  have hμ_singleton :
      (returnCycleOccupationMeasure P X x) ({x} : Set E) =
        ∑' z : E, (returnCycleOccupationMeasure P X x) ({z} : Set E) * ((κ ^ n) z ({x} : Set E)) :=
    hμinv.apply_singleton_eq_tsum_pow n x
  let f : E → ℝ≥0∞ :=
    fun z ↦ π ({x} : Set E) *
      ((returnCycleOccupationMeasure P X x) ({z} : Set E) * ((κ ^ n) z ({x} : Set E)))
  let g : E → ℝ≥0∞ :=
    fun z ↦ π ({z} : Set E) * ((κ ^ n) z ({x} : Set E))
  have hf_tsum :
      ∑' z : E, f z = π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({x} : Set E) := by
    -- Proof comment: scale the singleton invariance formula for the return-cycle occupation
    -- measure by the positive reference mass `π ({x})`.
    calc
      ∑' z : E, f z
          = π ({x} : Set E) *
              ∑' z : E, (returnCycleOccupationMeasure P X x) ({z} : Set E) * ((κ ^ n) z ({x} : Set E)) := by
              simp only [f, ENNReal.tsum_mul_left]
      _ = π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({x} : Set E) := by
            rw [← hμ_singleton]
  have hg_tsum :
      ∑' z : E, g z = π ({x} : Set E) := by
    -- Proof comment: the `n`-step singleton convolution of `π` at `x` is exactly `π ({x})`.
    exact hπ_singleton.symm
  have hf_tsum_ne_top : (∑' z : E, f z) ≠ ⊤ := by
    rw [hf_tsum,
      returnCycleOccupationMeasure_apply_singleton_self (κ := fun n ↦ κ ^ n) (P := P) (X := X) x, mul_one]
    exact (hπ_finite x).ne
  have hfg : ∀ z : E, f z ≤ g z := by
    intro z
    calc
      f z = (π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({z} : Set E)) *
          ((κ ^ n) z ({x} : Set E)) := by
            simp only [f, mul_assoc]
      _ ≤ π ({z} : Set E) * ((κ ^ n) z ({x} : Set E)) := by
            exact mul_le_mul_left (hLower z) ((κ ^ n) z ({x} : Set E))
      _ = g z := by simp only [g]
  have hfgy : f y < g y := by
    have hyx_ne_top : (κ ^ n) y ({x} : Set E) ≠ ⊤ := by
      rw [← hReal.transition_eq y n]
      exact measure_ne_top _ _
    calc
      f y = (π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E)) *
          ((κ ^ n) y ({x} : Set E)) := by
            simp only [f, mul_assoc]
      _ < π ({y} : Set E) * ((κ ^ n) y ({x} : Set E)) := by
            exact ENNReal.mul_lt_mul_left hyx_pos.ne' hyx_ne_top hgap
      _ = g y := by simp only [g]
  have hsum_lt : (∑' z : E, f z) < ∑' z : E, g z :=
    ENNReal.tsum_lt_tsum hf_tsum_ne_top hfg hfgy
  have hself_lt :
      π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({x} : Set E) < π ({x} : Set E) := by
    calc
      π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({x} : Set E) = ∑' z : E, f z := hf_tsum.symm
      _ < ∑' z : E, g z := hsum_lt
      _ = π ({x} : Set E) := hg_tsum
  rw [returnCycleOccupationMeasure_apply_singleton_self (κ := fun n ↦ κ ^ n) (P := P) (X := X) x, mul_one] at hself_lt
  exact lt_irrefl _ hself_lt

include κ P X in
/-- In an irreducible realization of the powers of `κ`, an invariant measure with finite
singleton masses and positive mass at a recurrent reference state agrees on each singleton
with the return-cycle occupation measure scaled by the reference-state mass. -/
lemma invariant_singleton_eq_mul_returnCycle [Countable E]
    (hirr : IsIrreducibleMarkovChain P X) {x : E}
    {π : Measure E}
    (hπ : Kernel.Invariant κ π)
    (hx : IsRecurrentState P X x)
    (hπ_finite : ∀ z : E, π ({z} : Set E) < ∞)
    (hπx_pos : 0 < π ({x} : Set E)) :
    ∀ y : E, π ({y} : Set E) = π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E) := by
  intro y
  have hLower :
      π ({y} : Set E) ≥ π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E) :=
    returnCycle_mul_le_invariant_singleton
      (κ := κ) (P := P) (X := X) hπ hx hπ_finite hπx_pos y
  have hnot_gt :
      ¬ π ({y} : Set E) > π ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E) := by
    intro hgap
    have hstep :
        ∃ n : ℕ, 0 < n ∧ 0 < (κ ^ n) y ({x} : Set E) :=
      existsPosStepMass_of_everHitsProbability_pos
        (κ := fun n ↦ κ ^ n) (P := P) (X := X) (x := y) (y := x) (hirr y x)
    exact strictGapAgainstReturnCyclePropagatesToReference
      (κ := κ) (P := P) (X := X) hπ hx hπ_finite hπx_pos
      (fun z ↦ returnCycle_mul_le_invariant_singleton
        (κ := κ) (P := P) (X := X) hπ hx hπ_finite hπx_pos z)
      hgap hstep
  exact le_antisymm (le_of_not_gt hnot_gt) hLower

include κ P X in
/-- For the powers of a kernel realized by an irreducible recurrent chain on a discrete
measurable state space, two nonzero invariant measures with finite singleton masses are
proportional by a strictly positive finite scalar. -/
theorem invariantMeasures_unique_up_to_scale_of_irreducible_recurrent
    (hirr : IsIrreducibleMarkovChain P X) (hrec : IsRecurrentMarkovChain P X) {μ ν : Measure E}
    (hμ : Kernel.Invariant κ μ)
    (hν : Kernel.Invariant κ ν)
    (hμ_finite : ∀ x : E, μ ({x} : Set E) < ∞)
    (hν_finite : ∀ x : E, ν ({x} : Set E) < ∞)
    (hμ_ne : μ ≠ 0) (hν_ne : ν ≠ 0) :
    ∃ c : NNReal, 0 < c ∧ ν = (c : ℝ≥0∞) • μ := by
  classical
  -- Local instance justification (proof-local temporary data): singleton extensionality needs Countable E, derived from irreducibility of this realization.
  let : Countable E := hirr.countable (κ := κ)
  obtain ⟨x, hμx_pos⟩ := existsPositiveSingletonMassOfNeZero
    (π := μ) hμ_ne
  have hx : IsRecurrentState P X x := hrec x
  -- Proof comment: first identify both invariant measures through the same return-cycle
  -- occupation measure rooted at the recurrent reference state `x`.
  have hμ_singleton :
      ∀ y : E, μ ({y} : Set E) = μ ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E) :=
    invariant_singleton_eq_mul_returnCycle
      (κ := κ) (P := P) (X := X) hirr hμ hx hμ_finite hμx_pos
  obtain ⟨z, hνz_pos⟩ := existsPositiveSingletonMassOfNeZero
    (π := ν) hν_ne
  have hzx_step :
      ∃ n : ℕ, 0 < n ∧ 0 < (κ ^ n) z ({x} : Set E) := by
    exact existsPosStepMass_of_everHitsProbability_pos
      (κ := fun n ↦ κ ^ n) (P := P) (X := X) (x := z) (y := x) (hirr z x)
  have hνx_pos : 0 < ν ({x} : Set E) := by
    -- Proof comment: irreducibility reaches the chosen reference state `x`, and invariance
    -- transports the positive singleton mass of `ν` along that positive-time step.
    exact singletonMass_pos_of_invariant_of_posStepMass
      hReal.semigroup (by simpa using hν) hνz_pos hzx_step
  have hν_singleton :
      ∀ y : E, ν ({y} : Set E) = ν ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E) :=
    invariant_singleton_eq_mul_returnCycle
      (κ := κ) (P := P) (X := X) hirr hν hx hν_finite hνx_pos
  have hratio_finite : ν ({x} : Set E) / μ ({x} : Set E) < ∞ :=
    ENNReal.div_lt_top (hν_finite x).ne hμx_pos.ne'
  have hratio_pos : 0 < ν ({x} : Set E) / μ ({x} : Set E) := by
    exact (ENNReal.div_pos_iff).2 ⟨hνx_pos.ne', (hμ_finite x).ne⟩
  let c : NNReal := (ν ({x} : Set E) / μ ({x} : Set E)).toNNReal
  have hc_pos : 0 < c := by
    exact ENNReal.toNNReal_pos hratio_pos.ne' (ne_of_lt hratio_finite)
  have hc_coe :
      (c : ℝ≥0∞) = ν ({x} : Set E) / μ ({x} : Set E) := by
    simpa [c] using (ENNReal.coe_toNNReal (ne_of_lt hratio_finite))
  refine ⟨c, hc_pos, ?_⟩
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.smul_apply]
  calc
    ν ({y} : Set E) = ν ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E) := hν_singleton y
    _ = ((ν ({x} : Set E) / μ ({x} : Set E)) * μ ({x} : Set E)) *
          (returnCycleOccupationMeasure P X x) ({y} : Set E) := by
            rw [ENNReal.div_mul_cancel hμx_pos.ne' (hμ_finite x).ne]
    _ = (ν ({x} : Set E) / μ ({x} : Set E)) *
          (μ ({x} : Set E) * (returnCycleOccupationMeasure P X x) ({y} : Set E)) := by
            rw [mul_assoc, mul_left_comm]
    _ = (ν ({x} : Set E) / μ ({x} : Set E)) * μ ({y} : Set E) := by
          rw [← hμ_singleton y]
    _ = (c : ℝ≥0∞) * μ ({y} : Set E) := by
          rw [hc_coe]

include κ P X in
/-- For a count-irreducible kernel whose powers have a recurrent realization on a discrete
measurable state space, two nonzero invariant measures with finite singleton masses are
proportional by a strictly positive finite scalar. -/
theorem invariantMeasures_unique_up_to_scale_of_count_irreducible
    [Kernel.IsIrreducible (Measure.count : Measure E) κ]
    (hrec : IsRecurrentMarkovChain P X) {μ ν : Measure E}
    (hμ : Kernel.Invariant κ μ)
    (hν : Kernel.Invariant κ ν)
    (hμ_finite : ∀ x : E, μ ({x} : Set E) < ∞)
    (hν_finite : ∀ x : E, ν ({x} : Set E) < ∞)
    (hμ_ne : μ ≠ 0) (hν_ne : ν ≠ 0) :
    ∃ c : NNReal, 0 < c ∧ ν = (c : ℝ≥0∞) • μ := by
  let hirr : IsIrreducibleMarkovChain P X := by
    have hgreen :
        ∀ ⦃x y : E⦄, x ≠ y → 0 < greenFunctionFrom P X 1 x y := by
      intro x y hxy
      have hy_pos : 0 < (Measure.count : Measure E) ({y} : Set E) := by
        simp
      -- Proof comment: kernel irreducibility gives a positive singleton mass at some positive
      -- time, and the positive-time Green function records that positive step.
      rcases (inferInstance : Kernel.IsIrreducible (Measure.count : Measure E) κ).irreducible
          (A := ({y} : Set E)) (MeasurableSet.singleton y) hy_pos x with ⟨n, hn⟩
      have hn_pos : 0 < n := by
        by_contra hn_pos
        have hn_zero : n = 0 := Nat.eq_zero_of_not_pos hn_pos
        subst hn_zero
        have hzero : ((κ ^ 0) x) ({y} : Set E) = 0 := by
          change (Kernel.id x) ({y} : Set E) = 0
          simp [Kernel.id_apply, hxy]
        rw [hzero] at hn
        exact lt_irrefl _ hn
      exact greenFunctionFrom_one_pos_of_posStepMass
        (κ := fun m ↦ κ ^ m) P X hn_pos hn
    exact
      (isIrreducibleMarkovChain_iff_greenFunctionFrom_one_pos_offDiagonal
        (κ := fun n ↦ κ ^ n) P X).2 hgreen
  -- Proof comment: now apply the proportionality result for the irreducible recurrent realization.
  exact invariantMeasures_unique_up_to_scale_of_irreducible_recurrent
    (κ := κ) (P := P) (X := X) hirr
    hrec hμ hν hμ_finite hν_finite hμ_ne hν_ne

end


omit [MeasurableSpace E] [DiscreteMeasurableSpace E] in
/-- A recurrent state cannot be transient, since its positive-time self-hit probability is one. -/
private lemma recurrentState_not_transient
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    {x : E} (hx : IsRecurrentState P X x) :
    ¬ IsTransientState P X x := by
  rw [IsTransientState, hx]
  simp

/-- A positive probability of hitting `x` from `y` in positive time transports positive
invariant singleton mass from `y` to `x`. -/
private lemma singletonMass_pos_of_invariantDistribution_of_hit_pos
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    {μ : ProbabilityMeasure E} {x y : E}
    (hμ : μ ∈ invariantDistributions (discreteMatrixKernel p))
    (hymass : 0 < (μ : Measure E) ({y} : Set E))
    (hyx : 0 < everHitsProbability P X y x) :
    0 < (μ : Measure E) ({x} : Set E) := by
  have hμinv : Kernel.Invariant (discreteMatrixKernel p ^ 1) (μ : Measure E) := by
    simpa only [pow_one] using (mem_invariantDistributions_iff (discreteMatrixKernel p) μ).1 hμ
  have hstep : ∃ n : ℕ, 0 < n ∧ 0 < (discreteMatrixKernel p ^ n) y ({x} : Set E) :=
    existsPosStepMass_of_everHitsProbability_pos
      (κ := fun n ↦ discreteMatrixKernel p ^ n) hyx
  exact singletonMass_pos_of_invariant_of_posStepMass hReal.semigroup hμinv hymass hstep

/-- On a countable discrete state space, a state charged by an invariant probability
distribution is recurrent. -/
private lemma recurrentState_of_invariantDistribution_mass_pos
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [Countable E] {μ : ProbabilityMeasure E} {x : E}
    (hμ : μ ∈ invariantDistributions (discreteMatrixKernel p))
    (hxmass : 0 < (μ : Measure E) ({x} : Set E)) :
    IsRecurrentState P X x := by
  have hμinv : Kernel.Invariant (discreteMatrixKernel p ^ 1) (μ : Measure E) := by
    simpa only [pow_one] using (mem_invariantDistributions_iff (discreteMatrixKernel p) μ).1 hμ
  have hxPositive : IsPositiveRecurrentState P X x :=
    posRecurrent_of_invariantMass_pos (κ := fun n ↦ discreteMatrixKernel p ^ n) hμinv hxmass
  exact positiveRecurrentState_isRecurrentState (κ := fun n ↦ discreteMatrixKernel p ^ n)
    x hxPositive

/-- Every invariant probability distribution on a countable discrete state space charges
some recurrent state. -/
private lemma exists_recurrentState_of_invariantDistribution
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [Countable E] {μ : ProbabilityMeasure E}
    (hμ : μ ∈ invariantDistributions (discreteMatrixKernel p)) :
    ∃ x : E, IsRecurrentState P X x := by
  obtain ⟨x, hxmass⟩ := existsPositiveSingletonMassOfNeZero
    (IsProbabilityMeasure.ne_zero (μ : Measure E))
  exact ⟨x, recurrentState_of_invariantDistribution_mass_pos p P X hμ hxmass⟩

/-- If every state of a realized chain on a countable discrete space is transient,
a probability measure cannot be invariant for its transition kernel. -/
private lemma not_mem_invariantDistributions_of_all_transient
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [Countable E] {μ : ProbabilityMeasure E}
    (htransient : ∀ x : E, IsTransientState P X x) :
    μ ∉ invariantDistributions (discreteMatrixKernel p) := by
  intro hμ
  obtain ⟨x, hxrec⟩ := exists_recurrentState_of_invariantDistribution p P X hμ
  exact recurrentState_not_transient hxrec (htransient x)

/-- If every state of a countable discrete realization of the powers of
`discreteMatrixKernel p` is transient, the kernel has no invariant probability distribution. -/
theorem invariantDistributions_eq_empty_of_all_transient
    {E : Type v} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {Ω : Type u} [MeasurableSpace Ω]
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [Countable E]
    (htransient : ∀ x : E, IsTransientState P X x) :
    invariantDistributions (discreteMatrixKernel p) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  intro μ
  exact not_mem_invariantDistributions_of_all_transient p P X htransient

/-- If an irreducible countable discrete realization of the powers of
`discreteMatrixKernel p` has a transient state, the kernel has no invariant probability
distribution. -/
theorem invariantDistributions_eq_empty_of_irreducible_transient
    {E : Type v} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {Ω : Type u} [MeasurableSpace Ω]
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [Countable E]
    (hirr : IsIrreducibleMarkovChain P X)
    (htransient : ∃ x : E, IsTransientState P X x) :
    invariantDistributions (discreteMatrixKernel p) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  intro μ hμ
  obtain ⟨x, hxtransient⟩ := htransient
  obtain ⟨y, hymass⟩ := existsPositiveSingletonMassOfNeZero
    (IsProbabilityMeasure.ne_zero (μ : Measure E))
  have hxmass := singletonMass_pos_of_invariantDistribution_of_hit_pos p P X hμ hymass (hirr y x)
  have hxrec := recurrentState_of_invariantDistribution_mass_pos p P X hμ hxmass
  exact recurrentState_not_transient hxrec hxtransient

end ProbabilityTheory
