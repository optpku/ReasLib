/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.TimePartition
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Step approximations on time partitions

A partition row gives a step function on `[0, T]` by sampling a real-valued
function at the predecessor of each time in that row. The module expresses this
step function as a constant plus a finite linear combination of indicators of
closed initial intervals.

For a continuous function and an admissible sequence of partitions, uniform
continuity on `[0, T]` and the vanishing mesh give a step approximation to any
prescribed positive uniform error.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

noncomputable section

/-- The canonical coarse staircase on `[0,T]` built from the
`m`-th partition row, written as a constant plus nested prefix indicators. -/
def coarseIccStep
    (f : NNReal → ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (m : ℕ) (T : NNReal) : NNReal → ℝ :=
  fun s ↦
    f (P m (partitionBoundIndex P m T - 1)) +
      Finset.sum (Finset.range (partitionBoundIndex P m T - 1)) fun i ↦
        (f (P m i) - f (P m (i + 1))) *
          Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ)) s

/-- On `[0,T]`, the canonical coarse `Set.Icc`-staircase equals the
value of `f` at the predecessor partition point of the evaluation time. -/
lemma coarseIccStep_eq_partitionPredecessorValue
    (f : NNReal → ℝ) (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (m : ℕ) (T s : NNReal) (hsT : s ∈ Set.Icc 0 T) :
    coarseIccStep f P m T s = f (partitionPredecessorPoint P m s) := by
  let N := partitionBoundIndex P m T
  let q := partitionBoundIndex P m s
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have hs0 : s = 0 := by
      have hzero : P m 0 = 0 := hP.zero_eq m
      have hle0 : s ≤ P m 0 := by
        simpa [q, hq] using le_partitionBoundIndex_time P m s
      have hs_le_zero : s ≤ 0 := by simpa [hzero] using hle0
      exact le_antisymm hs_le_zero hsT.1
    have hpred : partitionPredecessorPoint P m s = P m 0 := by
      simp [partitionPredecessorPoint, q, hq]
    have hall :
        ∀ i ∈ Finset.range (N - 1),
          Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ)) s = 1 := by
      intro i hi
      have hs_mem : s ∈ Set.Icc 0 (P m (i + 1)) := by
        constructor
        · simpa [hs0] using hsT.1
        · simpa [hs0] using (bot_le : (0 : NNReal) ≤ P m (i + 1))
      simp [hs_mem]
    have hallTerm :
        ∀ i ∈ Finset.range (N - 1),
          (f (P m i) - f (P m (i + 1))) *
              Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ)) s =
            (f (P m i) - f (P m (i + 1))) := by
      intro i hi
      rw [hall i hi, mul_one]
    -- Proof comment: when `s = 0`, every prefix indicator is active and the staircase telescopes
    -- back to the initial endpoint value.
    calc
      coarseIccStep f P m T s
          = f (P m (N - 1)) +
              Finset.sum (Finset.range (N - 1)) (fun i ↦ f (P m i) - f (P m (i + 1))) := by
                rw [coarseIccStep]
                simp only [N]
                congr 1
                refine Finset.sum_congr rfl ?_
                intro i hi
                exact hallTerm i hi
      _ = f (P m 0) := by
            rw [Finset.sum_range_sub']
            ring
      _ = f (partitionPredecessorPoint P m s) := by
            simpa [hpred] using congrArg f hpred.symm
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, q = j + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
    have hq_le_N : q ≤ N := by
      simpa [q, N] using TimePartition.boundIndex_monotone P m hsT.2
    have hj_lt_N : j < N := by
      have : j + 1 ≤ N := by simpa [hj] using hq_le_N
      exact lt_of_lt_of_le (Nat.lt_succ_self j) this
    have hj_le_Nm1 : j ≤ N - 1 := Nat.le_pred_of_lt hj_lt_N
    have hpred : partitionPredecessorPoint P m s = P m j := by
      simp [partitionPredecessorPoint, q, hj]
    let term : ℕ → ℝ := fun i ↦
      (f (P m i) - f (P m (i + 1))) *
        Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ)) s
    have hsplit :
        Finset.sum (Finset.range (N - 1)) term =
          Finset.sum (Finset.range j) term + Finset.sum (Finset.Ico j (N - 1)) term := by
      symm
      exact Finset.sum_range_add_sum_Ico term hj_le_Nm1
    have hleft :
        Finset.sum (Finset.range j) term = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      have hi_lt : i < j := Finset.mem_range.mp hi
      have hi_lt_q : i + 1 < q := by simpa [hj] using Nat.succ_lt_succ hi_lt
      have hi_time : P m (i + 1) < s :=
        TimePartition.point_lt_time_of_lt_boundIndex P m (i + 1) s hi_lt_q
      have hnotmem : s ∉ Set.Icc 0 (P m (i + 1)) := by
        simp [Set.mem_Icc, not_le_of_gt hi_time]
      -- Proof comment: before the predecessor interval, the corresponding prefix indicators are
      -- already off.
      simp [term, hnotmem]
    have hright :
        Finset.sum (Finset.Ico j (N - 1)) term =
          Finset.sum (Finset.Ico j (N - 1)) (fun i ↦ f (P m i) - f (P m (i + 1))) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hq_time : s ≤ P m (j + 1) := by
        simpa [q, hj] using le_partitionBoundIndex_time P m s
      have hi_ge : j ≤ i := (Finset.mem_Ico.mp hi).1
      have hs_le : s ≤ P m (i + 1) := by
        refine le_trans hq_time ?_
        exact
          (hP.strictMono m).monotone
            (Nat.succ_le_succ hi_ge)
      have hs_mem : s ∈ Set.Icc 0 (P m (i + 1)) := ⟨hsT.1, hs_le⟩
      -- Proof comment: from the predecessor interval onward, every prefix indicator is active.
      simp [term, hs_mem]
    have htail :
        Finset.sum (Finset.Ico j (N - 1)) (fun i ↦ f (P m i) - f (P m (i + 1))) =
          f (P m j) - f (P m (N - 1)) := by
      rw [Finset.sum_Ico_eq_sub _ hj_le_Nm1, Finset.sum_range_sub', Finset.sum_range_sub']
      ring
    -- Proof comment: once the zero and one regions are separated, the remaining finite
    -- difference sum telescopes to the predecessor endpoint value.
    calc
      coarseIccStep f P m T s
          = f (P m (N - 1)) + Finset.sum (Finset.range (N - 1)) term := by
              simp [coarseIccStep, N, term]
      _ = f (P m (N - 1)) +
            (Finset.sum (Finset.range j) term + Finset.sum (Finset.Ico j (N - 1)) term) := by
              rw [hsplit]
      _ = f (P m (N - 1)) + Finset.sum (Finset.Ico j (N - 1)) term := by
              simp [hleft]
      _ = f (P m (N - 1)) +
            Finset.sum (Finset.Ico j (N - 1)) (fun i ↦ f (P m i) - f (P m (i + 1))) := by
              rw [hright]
      _ = f (P m j) := by
            rw [htail]
            ring
      _ = f (partitionPredecessorPoint P m s) := by
            simpa [hpred] using congrArg f hpred.symm

/-- Some coarse `Set.Icc`-staircase uniformly approximates the
continuous weight `f` on `[0,T]`. -/
lemma TimePartition.exists_coarseIccStep_approx
    (f : NNReal → ℝ) (hf : Continuous f)
    (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (T : NNReal) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ s ∈ Set.Icc 0 T, |f s - coarseIccStep f P m T s| ≤ ε := by
  have hUC :
      UniformContinuousOn f (Set.Icc 0 T) :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : NNReal) T)).uniformContinuousOn_of_continuous
      hf.continuousOn
  rcases (Metric.uniformContinuousOn_iff_le.mp hUC) ε hε with ⟨δ, hδ, hδclose⟩
  have hmesh :
      ∀ᶠ m in atTop, partitionMesh P m ≤ ENNReal.ofReal δ := by
    rcases
        (ENNReal.tendsto_atTop_zero.mp
          hP.mesh_tendsto_zero)
          (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) with
      ⟨M, hM⟩
    exact Filter.eventually_atTop.2 ⟨M, hM⟩
  rcases Filter.eventually_atTop.1 hmesh with ⟨m, hm⟩
  have hm0 : partitionMesh P m ≤ ENNReal.ofReal δ := hm m le_rfl
  refine ⟨m, ?_⟩
  intro s hs
  have hpred_mem : partitionPredecessorPoint P m s ∈ Set.Icc 0 T := by
    constructor
    · exact bot_le
    · exact le_trans (partitionPredecessorPoint_le_time P m s) hs.2
  have hpred_dist :
      dist s (partitionPredecessorPoint P m s) ≤ δ := by
    have hedist :
        edist s (partitionPredecessorPoint P m s) ≤ partitionMesh P m := by
      simpa [edist_comm] using partitionPredecessorPointWithinMesh P m s
    have hedist' :
        edist s (partitionPredecessorPoint P m s) ≤ ENNReal.ofReal δ :=
      le_trans hedist hm0
    exact
      (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
        (by simpa [edist_dist] using hedist')
  have hclose :
      dist (f s) (f (partitionPredecessorPoint P m s)) ≤ ε :=
    hδclose s hs (partitionPredecessorPoint P m s) hpred_mem hpred_dist
  -- Proof comment: the staircase value is the predecessor-point sample of `f`, and that sample
  -- stays within one mesh width of `s`.
  simpa [Real.dist_eq, coarseIccStep_eq_partitionPredecessorValue f P m T s hs] using hclose
