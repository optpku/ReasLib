/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.FirstHit
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Kernel.Irreducible
public import ReasLib.Probability.RandomWalk.PotentialEntrance
import ReasLib.Probability.Process.EntranceTime
import ReasLib.Probability.Process.Markov.Communication
import ReasLib.Probability.Process.Markov.Irreducibility

/-!
# Voltage and hitting probabilities on finite networks

In a finite irreducible conductance network, the electrical potential with boundary
values zero and one equals the probability that the associated walk first enters the
two-point boundary at the vertex assigned one. The walk reaches the boundary almost
surely, and first entrance includes time zero, so the formula holds from every
starting vertex. For distinct boundary vertices it is the probability of visiting
the vertex assigned one before the vertex assigned zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {E : Type u} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {Ω : Type v} [MeasurableSpace Ω]

/-- The finite first-entrance probability at `oneVertex` is the zero-one boundary
datum for a deterministic start in `{zeroVertex, oneVertex}`. -/
private lemma F_A_eq_boundaryDatum_on_boundary
    {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    {zeroVertex oneVertex x : E} (hx : x ∈ ({zeroVertex, oneVertex} : Set E)) :
    F_A P X ({zeroVertex} : Set E) x oneVertex =
      @ite ℝ (x = oneVertex) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hOne : x = oneVertex
  · subst x
    let μ : Measure Ω := (P oneVertex : Measure Ω)
    let S : Set Ω := {ω | X 0 ω = oneVertex}
    have hStart : μ S = 1 := by
      simpa only [μ, S, Set.preimage, Set.mem_singleton_iff] using
        hReal.initial_singleton oneVertex
    have hSubset : S ⊆ firstEntranceAtStateEvent X ({zeroVertex} : Set E) oneVertex := by
      intro ω hω
      have hτ0 :
          hittingAfter X (insert oneVertex ({zeroVertex} : Set E)) 0 ω = 0 := by
        refine le_antisymm ?_ (le_hittingAfter (u := X) (s := insert oneVertex ({zeroVertex} : Set E))
          (n := 0) ω)
        have hmem : X 0 ω ∈ insert oneVertex ({zeroVertex} : Set E) := by
          left
          simpa [S] using hω
        exact hittingAfter_le_of_mem (u := X) (s := insert oneVertex ({zeroVertex} : Set E))
          (n := 0) (ω := ω) (by simp) hmem
      have hstop :
          stoppedValue X (hittingAfter X (insert oneVertex ({zeroVertex} : Set E)) 0) ω = X 0 ω := by
        simp [stoppedValue, hτ0]
      constructor
      · simp [hτ0]
      · exact hstop.trans hω
    have hEvent : μ (firstEntranceAtStateEvent X ({zeroVertex} : Set E) oneVertex) = 1 := by
      refine le_antisymm ?_ ?_
      · calc
          μ (firstEntranceAtStateEvent X ({zeroVertex} : Set E) oneVertex) ≤ μ Set.univ := by
            exact measure_mono (by intro ω hω; simp)
          _ = 1 := by simp [μ]
      · calc
          1 = μ S := hStart.symm
          _ ≤ μ (firstEntranceAtStateEvent X ({zeroVertex} : Set E) oneVertex) := measure_mono hSubset
    -- Proof comment: starting at `oneVertex` forces the first boundary hit to be `oneVertex`.
    simpa [F_A, Measure.real_def, μ] using congrArg ENNReal.toReal hEvent
  · have hZero : x = zeroVertex := by
      exact (Set.mem_insert_iff.mp hx).resolve_right
        (fun h ↦ hOne (Set.mem_singleton_iff.mp h))
    subst x
    let μ : Measure Ω := (P zeroVertex : Measure Ω)
    let S : Set Ω := {ω | X 0 ω = zeroVertex}
    have hStart : μ S = 1 := by
      simpa only [μ, S, Set.preimage, Set.mem_singleton_iff] using
        hReal.initial_singleton zeroVertex
    have hSubset : firstEntranceAtStateEvent X ({zeroVertex} : Set E) oneVertex ⊆ Sᶜ := by
      intro ω hω hzero
      have hzeroState : X 0 ω = zeroVertex := by
        simpa [S] using hzero
      have hτ0 :
          hittingAfter X (insert oneVertex ({zeroVertex} : Set E)) 0 ω = 0 := by
        refine le_antisymm ?_ (le_hittingAfter (u := X) (s := insert oneVertex ({zeroVertex} : Set E))
          (n := 0) ω)
        have hmem : X 0 ω ∈ insert oneVertex ({zeroVertex} : Set E) := by
          simp [hzeroState]
        exact hittingAfter_le_of_mem (u := X) (s := insert oneVertex ({zeroVertex} : Set E))
          (n := 0) (ω := ω) (by simp) hmem
      have hOneAtZero : X 0 ω = oneVertex := by
        simpa [firstEntranceAtStateEvent, Set.mem_insert_iff, Set.mem_singleton_iff, stoppedValue, hτ0]
          using hω.2
      exact hOne (hzeroState.symm.trans hOneAtZero)
    have hComp : μ (Sᶜ) = 0 := by
      have hS_meas : MeasurableSet S := by
        simpa only [S, Set.preimage, Set.mem_singleton_iff] using
          hReal.measurable_process 0 (MeasurableSet.singleton zeroVertex)
      have hFinite : μ S ≠ ∞ := by
        rw [hStart]
        simp
      rw [measure_compl hS_meas hFinite, hStart]
      simp [μ]
    have hEvent : μ (firstEntranceAtStateEvent X ({zeroVertex} : Set E) oneVertex) = 0 := by
      exact measure_mono_null hSubset hComp
    -- Proof comment: starting at `zeroVertex ≠ oneVertex` forces the immediate boundary hit to
    -- occur at `zeroVertex`, so the `oneVertex` event has probability `0`.
    simpa [F_A, Measure.real_def, μ, hOne] using congrArg ENNReal.toReal hEvent

/-- For a start outside the boundary pair, searching from time one gives the same
first-entrance probability at `oneVertex` as searching from time zero. -/
private lemma boundaryHitDistribution_eq_F_A_of_not_mem_boundary
    {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    {zeroVertex oneVertex x : E} (hx : x ∉ ({zeroVertex, oneVertex} : Set E)) :
    ((P x : Measure Ω)
      {ω | hittingAfter X ({zeroVertex, oneVertex} : Set E) 1 ω < ⊤ ∧
          stoppedValue X (hittingAfter X ({zeroVertex, oneVertex} : Set E) 1) ω =
            oneVertex}).toReal =
      F_A P X ({zeroVertex} : Set E) x oneVertex := by
  let μ : Measure Ω := (P x : Measure Ω)
  have hEventAE :
      {ω | hittingAfter X ({zeroVertex, oneVertex} : Set E) 1 ω < ⊤ ∧
          stoppedValue X (hittingAfter X ({zeroVertex, oneVertex} : Set E) 1) ω = oneVertex} =ᵐ[μ]
        firstEntranceAtStateEvent X ({zeroVertex} : Set E) oneVertex := by
    have hBoundarySet :
        ({oneVertex, zeroVertex} : Set E) = ({zeroVertex, oneVertex} : Set E) := by
      ext z
      simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
    have hstart : ∀ᵐ ω ∂μ, X 0 ω = x := hReal.initialState_ae_eq_start x
    filter_upwards [hstart] with ω hω
    have hx0 : X 0 ω ∉ ({zeroVertex, oneVertex} : Set E) := by
      simpa [hω] using hx
    have hτeq :
        hittingAfter X ({zeroVertex, oneVertex} : Set E) 0 ω =
          hittingAfter X ({zeroVertex, oneVertex} : Set E) 1 ω :=
      hittingAfter_zero_eq_one_of_not_mem_initial (X := X) (A := ({zeroVertex, oneVertex} : Set E))
        hx0
    have hstopEq :
        stoppedValue X (hittingAfter X ({zeroVertex, oneVertex} : Set E) 0) ω =
          stoppedValue X (hittingAfter X ({zeroVertex, oneVertex} : Set E) 1) ω := by
      simpa [stoppedValue] using congrArg (fun t : ℕ∞ ↦ X t.untopA ω) hτeq
    -- Outside the boundary, the time-zero and time-one entrance events agree.
    change
      (hittingAfter X ({zeroVertex, oneVertex} : Set E) 1 ω < ⊤ ∧
        stoppedValue X (hittingAfter X ({zeroVertex, oneVertex} : Set E) 1) ω = oneVertex) =
      (hittingAfter X ({oneVertex, zeroVertex} : Set E) 0 ω < ⊤ ∧
        stoppedValue X (hittingAfter X ({oneVertex, zeroVertex} : Set E) 0) ω = oneVertex)
    rw [hBoundarySet, hτeq, hstopEq]
  rw [measure_congr hEventAE]
  simp [F_A, Measure.real_def, μ]

section

variable {p C : E → E → ℝ≥0∞}
variable [hWalk : IsRandomWalkWithWeights p C]
variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
variable [hIrred : Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel p)]

include p hWalk hReal hIrred

/-- On a finite irreducible conductance network, the electrical potential with the
prescribed zero-one boundary datum equals the probability of finite first entrance into
`{zeroVertex, oneVertex}` at `oneVertex`, allowing time zero. For distinct boundary vertices,
this is the probability of visiting `oneVertex` strictly before `zeroVertex`. In particular this
applies to simple random walk on a graph with unit resistors. The boundary is reached almost
surely, and the identity holds for every starting vertex. -/
theorem voltage_eq_probability_hit_one_before_zero
    {u : E → ℝ} {zeroVertex oneVertex x : E}
    (hu : IsElectricalPotential C ({zeroVertex, oneVertex} : Set E) u)
    (hboundary :
      Set.EqOn u (fun z : E ↦ @ite ℝ (z = oneVertex) (Classical.propDecidable _) 1 0)
        ({zeroVertex, oneVertex} : Set E)) :
    u x = F_A P X ({zeroVertex} : Set E) x oneVertex := by
  classical
  by_cases hx : x ∈ ({zeroVertex, oneVertex} : Set E)
  · rw [hboundary hx]
    exact (F_A_eq_boundaryDatum_on_boundary (p := p) (P := P) (X := X) hx).symm
  · let A : Set E := ({zeroVertex, oneVertex} : Set E)
    let B : Set Ω :=
      {ω | hittingAfter X A 1 ω < ⊤ ∧
          stoppedValue X (hittingAfter X A 1) ω = oneVertex}
    let μ : Measure Ω := (P x : Measure Ω)
    have hirr : IsIrreducibleMarkovChain P X :=
      IsMarkovProcessRealization.isIrreducibleMarkovChain
        (κ := discreteMatrixKernel p) (P := P) (X := X) hIrred
    have hrec : IsRecurrentMarkovChain P X :=
      isRecurrentMarkovChain_of_finite_count_irreducible p P X
    have hτ : μ {ω | hittingAfter X A 1 ω < ⊤} = 1 :=
      IsRecurrentState.hittingAfter_one_prob_eq_one (κ := fun n : ℕ ↦ discreteMatrixKernel p ^ n)
        (hrec x) (hirr x zeroVertex) (Set.mem_insert _ _)
    have hX_adapted : Adapted (processFiltration X) X := by
      rw [processFiltration_eq_generatedFiltration X hReal.measurable_process]
      exact adapted_generatedFiltration hReal.measurable_process
    have hτ_stop : IsStoppingTime (processFiltration X) (hittingAfter X A 1) := by
      simpa [A] using
        Adapted.isStoppingTime_hittingAfter
          (u := X) (s := A) (n := 1) hX_adapted MeasurableSet.of_discrete
    have hHitMeas : MeasurableSet {ω | hittingAfter X A 1 ω < ⊤} :=
      measurableSet_hittingAfter_lt_top hReal.measurable_process MeasurableSet.of_discrete 1
    have hB_eq :
        B = ⋃ n : ℕ, {ω | hittingAfter X A 1 ω = n.succ} ∩ {ω | X n.succ ω = oneVertex} := by
      ext ω
      constructor
      · intro hω
        have hne_top : hittingAfter X A 1 ω ≠ ⊤ := lt_top_iff_ne_top.mp hω.1
        lift hittingAfter X A 1 ω to ℕ using hne_top with m hm
        have hm_ne_zero : m ≠ 0 := by
          intro hm_zero
          have hm_pos_top : (1 : ℕ∞) ≤ hittingAfter X A 1 ω :=
            le_hittingAfter (u := X) (s := A) (n := 1) ω
          have hm_ge_one : 1 ≤ m := by
            have hge_m : (1 : ℕ∞) ≤ (m : ℕ∞) := by
              exact le_of_le_of_eq hm_pos_top hm.symm
            exact_mod_cast hge_m
          exact (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm_ge_one)) hm_zero
        rcases Nat.exists_eq_succ_of_ne_zero hm_ne_zero with ⟨n, rfl⟩
        have hτ_idx : (hittingAfter X A 1 ω).untopA = n.succ := by
          rw [← hm, WithTop.untopA_eq_untop (by simp)]
          exact (WithTop.untop_eq_iff (by simp)).2 rfl
        have hstop :
            stoppedValue X (hittingAfter X A 1) ω = X n.succ ω := by
          rw [stoppedValue, hτ_idx]
        refine Set.mem_iUnion.2 ⟨n, ?_⟩
        constructor
        · exact hm.symm
        · simpa [hstop] using hω.2
      · intro hω
        rcases Set.mem_iUnion.1 hω with ⟨n, hωn⟩
        rcases hωn with ⟨hτ, hX⟩
        have hτ' : hittingAfter X A 1 ω = n.succ := by
          simpa using hτ
        have hlt : hittingAfter X A 1 ω < ⊤ := by
          simpa [hτ']
        have hτ_idx : (hittingAfter X A 1 ω).untopA = n.succ := by
          rw [hτ', WithTop.untopA_eq_untop (by simp)]
          exact (WithTop.untop_eq_iff (by simp)).2 rfl
        have hstop :
            stoppedValue X (hittingAfter X A 1) ω = X n.succ ω := by
          rw [stoppedValue, hτ_idx]
        constructor
        · exact hlt
        · simpa [hstop] using hX
    have hBMeas : MeasurableSet B := by
      rw [hB_eq]
      refine MeasurableSet.iUnion fun n ↦ ?_
      have hτn_meas :
          MeasurableSet[processFiltration X n.succ] {ω | hittingAfter X A 1 ω = n.succ} :=
        hτ_stop.measurableSet_eq n.succ
      have hXn_meas :
          MeasurableSet[processFiltration X n.succ] {ω | X n.succ ω = oneVertex} := by
        simpa [Set.preimage] using hX_adapted n.succ (MeasurableSet.singleton oneVertex)
      exact
        ((processFiltration X).le n.succ) _
          (hτn_meas.inter hXn_meas)
    have hHitAE : ∀ᵐ ω ∂μ, hittingAfter X A 1 ω < ⊤ := (mem_ae_iff_prob_eq_one hHitMeas).2 hτ
    have hValueAE :
        (fun ω ↦ u (stoppedValue X (hittingAfter X A 1) ω)) =ᵐ[μ]
          Set.indicator B (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hHitAE] with ω hω
      have hmem :
          stoppedValue X (hittingAfter X A 1) ω ∈ A := by
        unfold stoppedValue
        exact hittingAfter_mem_set_of_ne_top (u := X) (s := A) (n := 1) (ω := ω) hω.ne
      have hvalue :
          u (stoppedValue X (hittingAfter X A 1) ω) =
            @ite ℝ (stoppedValue X (hittingAfter X A 1) ω = oneVertex)
              (Classical.propDecidable _) 1 0 :=
        hboundary hmem
      by_cases hone : stoppedValue X (hittingAfter X A 1) ω = oneVertex
      · have honeValue : u (stoppedValue X (hittingAfter X A 1) ω) = 1 := by
          simpa [hone] using hvalue
        simpa [B, hω, hone] using honeValue
      · have hnotOneValue : u (stoppedValue X (hittingAfter X A 1) ω) = 0 := by
          simpa [hone] using hvalue
        simpa [B, hω, hone] using hnotOneValue
    calc
      u x = ∫ ω, u (stoppedValue X (hittingAfter X A 1) ω) ∂μ := by
            simpa [A, μ] using
              electricalPotential_eq_expectation_at_firstEntrance
                (P := P) (X := X) (p := p) (C := C) (A := A) (u := u) (x := x) hu hx hτ
      _ = ∫ ω, Set.indicator B (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            exact integral_congr_ae hValueAE
      _ = (μ B).toReal := by
            simpa [Measure.real_def] using integral_indicator_const (μ := μ) (1 : ℝ) hBMeas
      _ = F_A P X ({zeroVertex} : Set E) x oneVertex := by
            simpa [A, B, μ] using
              boundaryHitDistribution_eq_F_A_of_not_mem_boundary
                (p := p) (P := P) (X := X)
                (zeroVertex := zeroVertex) (oneVertex := oneVertex) hx

end

end ProbabilityTheory
