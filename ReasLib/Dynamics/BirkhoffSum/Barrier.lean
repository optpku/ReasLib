/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Topology.Algebra.Ring.Real
public import ReasLib.Dynamics.BirkhoffSum.Measurable

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Barrier events for Birkhoff sums

A barrier event consists of points whose orbit sums at every positive time
exceed a fixed threshold of the form `1 / (k + 1)`. The events are measurable for
a measurable map and observable. If the orbit sums tend to positive infinity,
some iterate belongs to a barrier event.

When all partial sums have a common lower bound, each visit to a barrier event
adds at least its threshold to that bound for the final sum. Dividing by elapsed
time gives a lower bound for the Birkhoff average in terms of the visit frequency.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} {τ : Ω → Ω} {f : Ω → ℝ}

/-- The `k`-th barrier event consists of points whose orbit partial sums at every
positive time exceed `1 / (k + 1)`. -/
@[expose] def birkhoffSumBarrierEvent (τ : Ω → Ω) (f : Ω → ℝ) (k : ℕ) : Set Ω :=
  {ω | ∀ n : ℕ, (1 : ℝ) / (k + 1) < birkhoffSum τ f (n + 1) ω}

/-- For a measurable self-map and a measurable real observable, the barrier event is
measurable as a countable intersection of strict half-spaces for the orbit partial sums. -/
lemma measurableSet_birkhoffSumBarrierEvent [MeasurableSpace Ω]
    (hτ : Measurable τ) (hf : Measurable f) (k : ℕ) :
    MeasurableSet (birkhoffSumBarrierEvent τ f k) := by
  -- rewrite the barrier condition as one inequality for each positive time and
  -- intersect those measurable slices.
  suffices
      MeasurableSet
        (⋂ n : ℕ,
          {ω : Ω | (1 : ℝ) / (k + 1) <
            birkhoffSum τ f (n + 1) ω}) by
    simpa [birkhoffSumBarrierEvent, Set.ofPred_forall]
  refine MeasurableSet.iInter fun n : ℕ ↦ ?_
  exact measurableSet_lt measurable_const (measurable_birkhoffSum hτ hf (n + 1))

/-- Membership in the barrier is equivalent to the strict lower bound at every time `m ≥ 1`. -/
lemma mem_birkhoffSumBarrierEvent_iff {k : ℕ} {ω : Ω} :
    ω ∈ birkhoffSumBarrierEvent τ f k ↔
      ∀ m ≥ 1, (1 : ℝ) / (k + 1) < birkhoffSum τ f m ω := by
  constructor
  · intro h m hm
    rcases Nat.exists_eq_add_of_le hm with ⟨n, rfl⟩
    simpa [Nat.add_assoc, Nat.add_comm] using h n
  · intro h n
    simpa using h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))

/-- Starting at the `j`-th orbit point subtracts the initial `j`-term sum from the sum up to
time `j + m`. -/
private lemma birkhoffSum_iterate_eq_sub (τ : Ω → Ω) (f : Ω → ℝ) (j m : ℕ) (ω : Ω) :
    birkhoffSum τ f m (τ^[j] ω) =
      birkhoffSum τ f (j + m) ω -
        birkhoffSum τ f j ω := by
  -- split the long Birkhoff sum at time `j` and then move the initial block to the
  -- other side of the equality.
  have hsplit :
      birkhoffSum τ f (j + m) ω =
        birkhoffSum τ f j ω +
          birkhoffSum τ f m (τ^[j] ω) :=
    birkhoffSum_add_right_apply τ f j m ω
  have hsub :=
    congrArg
      (fun t : ℝ ↦ t - birkhoffSum τ f j ω)
      hsplit
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub.symm

/-- The indices strictly before `n` at which the orbit of `ω` visits the `k`-th barrier. -/
@[expose] noncomputable def birkhoffSumBarrierVisitTimes
    (τ : Ω → Ω) (f : Ω → ℝ) (k n : ℕ) (ω : Ω) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun i ↦ τ^[i] ω ∈ birkhoffSumBarrierEvent τ f k

/-- A barrier visit before time `n` is an index `i < n` whose orbit point lies in the barrier. -/
theorem mem_birkhoffSumBarrierVisitTimes_iff {k n i : ℕ} {ω : Ω} :
    i ∈ birkhoffSumBarrierVisitTimes τ f k n ω ↔
      i < n ∧ τ^[i] ω ∈ birkhoffSumBarrierEvent τ f k := by
  classical
  simp [birkhoffSumBarrierVisitTimes]

/-- A finite prefix of a real sequence has a last minimizer, with strictly greater values
at every later index in the prefix. -/
private lemma exists_last_prefix_minimum (S : ℕ → ℝ) (N : ℕ) :
    ∃ j ≤ N, (∀ i ≤ N, S j ≤ S i) ∧ ∀ ⦃i : ℕ⦄, j < i → i ≤ N → S j < S i := by
  classical
  -- choose the maximal index among all minimizers of the finite prefix so the
  -- required strict inequality at later prefix indices is built into the witness.
  let p : ℕ → Prop := fun j ↦ ∀ i ∈ Finset.range (N + 1), S j ≤ S i
  let minimizers : Finset ℕ :=
    (Finset.range (N + 1)).filter p
  have hminimizers_ne : minimizers.Nonempty := by
    obtain ⟨j, hj_mem, hj_min⟩ :=
      Finset.exists_min_image (Finset.range (N + 1)) S ⟨0, by simp⟩
    refine ⟨j, ?_⟩
    refine Finset.mem_filter.mpr ⟨hj_mem, ?_⟩
    intro i hi
    exact hj_min i hi
  let j : ℕ := minimizers.max' hminimizers_ne
  have hj_mem : j ∈ minimizers := Finset.max'_mem minimizers hminimizers_ne
  have hj_prop : ∀ i ∈ Finset.range (N + 1), S j ≤ S i := (Finset.mem_filter.mp hj_mem).2
  have hjN : j ≤ N := by
    exact Nat.lt_succ_iff.mp (by simpa [minimizers, p] using (Finset.mem_filter.mp hj_mem).1)
  refine ⟨j, hjN, ?_⟩
  constructor
  · intro i hiN
    exact hj_prop i (by simpa using Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hiN))
  · intro i hji hiN
    have hle : S j ≤ S i := by
      exact hj_prop i (by simpa using Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hiN))
    by_cases hEq : S j = S i
    · have hi_prefix : i ∈ Finset.range (N + 1) := by
        simpa using Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hiN)
      have hi_mem : i ∈ minimizers := by
        refine Finset.mem_filter.mpr ⟨hi_prefix, ?_⟩
        intro m hm
        calc
          S i = S j := hEq.symm
          _ ≤ S m := hj_prop m hm
      have hi_le_j : i ≤ j := Finset.le_max' minimizers i hi_mem
      exact (not_le_of_gt hji hi_le_j).elim
    · exact lt_of_le_of_ne hle hEq

/-- A last minimum in a finite prefix, followed by sums bounded below by one, gives a
strictly positive reciprocal barrier at the minimizing orbit point. -/
private lemma exists_barrier_of_last_prefix_minimum {ω : Ω} {N j : ℕ}
    (_hjN : j ≤ N)
    (hmin :
      ∀ i ≤ N,
        birkhoffSum τ f j ω ≤
          birkhoffSum τ f i ω)
    (hstrict :
      ∀ ⦃i : ℕ⦄,
        j < i → i ≤ N →
          birkhoffSum τ f j ω <
            birkhoffSum τ f i ω)
    (hTail :
      ∀ n ≥ N,
        1 ≤ birkhoffSum τ f n ω) :
    ∃ k : ℕ, τ^[j] ω ∈ birkhoffSumBarrierEvent τ f k := by
  let S : ℕ → ℝ := fun n ↦ birkhoffSum τ f n ω
  have hS0 : S 0 = 0 := by
    simp [S, birkhoffSum]
  have hSj_nonpos : S j ≤ 0 := by
    have hj0 : S j ≤ S 0 := hmin 0 (Nat.zero_le N)
    simpa [hS0] using hj0
  by_cases hExists : ∃ i : ℕ, j < i ∧ i ≤ N
  · classical
    -- isolate the finite positive gaps above the last minimum and choose the
    -- barrier from their minimum before rewriting shifted partial sums.
    obtain ⟨i₀, hj_i₀, hi₀N⟩ := hExists
    let active : Finset ℕ := Finset.Icc (j + 1) N
    have hactive_ne : active.Nonempty := by
      refine ⟨i₀, ?_⟩
      simp [active, Nat.succ_le_of_lt hj_i₀, hi₀N]
    obtain ⟨iMin, hiMin_mem, hiMin_min⟩ :=
      Finset.exists_min_image active (fun i ↦ S i - S j) hactive_ne
    have hiMin_gt : j < iMin := by
      exact lt_of_lt_of_le (Nat.lt_succ_self j) (Finset.mem_Icc.mp hiMin_mem).1
    have hiMinN : iMin ≤ N := (Finset.mem_Icc.mp hiMin_mem).2
    have hgap_pos : 0 < S iMin - S j := by
      have hstrict_pos : S j < S iMin := hstrict hiMin_gt hiMinN
      linarith
    let δ : ℝ := min 1 (S iMin - S j)
    have hδpos : 0 < δ := by
      dsimp [δ]
      positivity
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδpos
    refine ⟨k, (mem_birkhoffSumBarrierEvent_iff).2 ?_⟩
    intro m hm
    have hm_pos : 0 < m := Nat.succ_le_iff.mp hm
    have hshift :
        birkhoffSum τ f m (τ^[j] ω) =
          S (j + m) - S j := by
      simpa [S] using birkhoffSum_iterate_eq_sub τ f j m ω
    by_cases hmN : j + m ≤ N
    · -- inside the finite prefix, the chosen gap minimum controls all shifted sums.
      have hjm_mem : j + m ∈ active := by
        simp [active, hmN, Nat.succ_le_iff.mpr hm_pos]
      have hgap_lower : S iMin - S j ≤ S (j + m) - S j := hiMin_min (j + m) hjm_mem
      have hδ_le_gap : δ ≤ S (j + m) - S j := by
        exact le_trans (min_le_right 1 (S iMin - S j)) hgap_lower
      rw [hshift]
      exact lt_of_lt_of_le hk hδ_le_gap
    · -- once the time lies past `N`, eventual positivity and `S j ≤ 0` give a
      -- uniform lower bound by `1`.
      have htail : 1 ≤ S (j + m) := hTail (j + m) (le_of_not_ge hmN)
      have hgap_one : 1 ≤ S (j + m) - S j := by
        linarith
      have hδ_le_one : δ ≤ 1 := min_le_left 1 (S iMin - S j)
      rw [hshift]
      exact lt_of_lt_of_le hk (le_trans hδ_le_one hgap_one)
  · -- if there is no later prefix index, then `j = N`, so every positive-time
    -- shifted sum is already in the eventual tail and stays above the fixed barrier `1/2`.
    refine ⟨1, (mem_birkhoffSumBarrierEvent_iff).2 ?_⟩
    intro m hm
    have hm_pos : 0 < m := Nat.succ_le_iff.mp hm
    have hm_tail : ¬ j + m ≤ N := by
      intro hmN
      exact hExists ⟨j + m, by omega, hmN⟩
    have hshift :
        birkhoffSum τ f m (τ^[j] ω) =
          S (j + m) - S j := by
      simpa [S] using birkhoffSum_iterate_eq_sub τ f j m ω
    have htail : 1 ≤ S (j + m) := hTail (j + m) (le_of_not_ge hm_tail)
    have hgap_one : 1 ≤ S (j + m) - S j := by
      linarith
    rw [hshift]
    have hhalf : (1 : ℝ) / ((1 : ℕ) + 1) < 1 := by
      norm_num
    exact lt_of_lt_of_le hhalf hgap_one

/-- If the orbit partial sums tend to `+∞`, some iterate of the point lies in a barrier
with a strictly positive reciprocal threshold. -/
lemma exists_iterate_mem_birkhoffSumBarrierEvent_of_tendsto_atTop {ω : Ω}
    (hω :
      Tendsto
        (fun n ↦ birkhoffSum τ f n ω)
        atTop atTop) :
    ∃ j k : ℕ, τ^[j] ω ∈ birkhoffSumBarrierEvent τ f k := by
  let S : ℕ → ℝ := fun n ↦ birkhoffSum τ f n ω
  have hEventually : ∀ᶠ n in atTop, 1 ≤ S n := by
    simpa [S] using (tendsto_atTop.1 hω) (1 : ℝ)
  rcases Filter.mem_atTop_sets.mp hEventually with ⟨N, hN⟩
  obtain ⟨j, hjN, hmin, hstrict⟩ := exists_last_prefix_minimum S N
  have hTail : ∀ n ≥ N, 1 ≤ S n := by
    intro n hn
    exact hN n hn
  rcases exists_barrier_of_last_prefix_minimum (ω := ω) hjN
      (by simpa [S] using hmin)
      (by simpa [S] using hstrict)
      (by simpa [S] using hTail) with ⟨k, hk⟩
  exact ⟨j, k, hk⟩

/-- The Birkhoff sum of the real-valued barrier indicator counts the visits to the barrier. -/
lemma birkhoffSum_barrierIndicator_eq_card (τ : Ω → Ω) (f : Ω → ℝ) (k n : ℕ) (ω : Ω) :
    birkhoffSum τ ((birkhoffSumBarrierEvent τ f k).indicator (fun _ : Ω ↦ (1 : ℝ))) n ω =
      (birkhoffSumBarrierVisitTimes τ f k n ω).card := by
  classical
  -- unfold the Birkhoff sum into a finite `0`/`1` sum and identify it with the
  -- filtered range cardinality of barrier-visit times.
  simp only [birkhoffSum, Set.indicator_apply, Finset.sum_boole, birkhoffSumBarrierVisitTimes]

/-- Each barrier visit adds at least the barrier threshold to a global lower bound for
the orbit partial sums. -/
private lemma birkhoffSum_ge_barrierVisitLowerBound {ω : Ω} {L : ℝ} {k n : ℕ}
    (hL :
      ∀ m : ℕ,
        L ≤ birkhoffSum τ f m ω) :
    L + (1 : ℝ) / (k + 1) * (birkhoffSumBarrierVisitTimes τ f k n ω).card ≤
      birkhoffSum τ f n ω := by
  classical
  let ε : ℝ := (1 : ℝ) / (k + 1)
  let S : ℕ → ℝ := fun m ↦ birkhoffSum τ f m ω
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  -- recurse on the maximal barrier visit before `n`, so the counting step is
  -- a single card decomposition plus one barrier increment.
  induction n using Nat.strong_induction_on with
  | h n ih =>
  by_cases hVisits : (birkhoffSumBarrierVisitTimes τ f k n ω).Nonempty
  · let visits : Finset ℕ := birkhoffSumBarrierVisitTimes τ f k n ω
    let i : ℕ := visits.max' hVisits
    have hi_mem : i ∈ visits := Finset.max'_mem visits hVisits
    have hi_props : i < n ∧ τ^[i] ω ∈ birkhoffSumBarrierEvent τ f k := by
      exact mem_birkhoffSumBarrierVisitTimes_iff.mp hi_mem
    have hi_lt_n : i < n := hi_props.1
    have hi_barrier : τ^[i] ω ∈ birkhoffSumBarrierEvent τ f k := hi_props.2
    have hprev_eq : birkhoffSumBarrierVisitTimes τ f k i ω = visits.erase i := by
      ext j
      constructor
      · intro hj
        have hj_props : j < i ∧ τ^[j] ω ∈ birkhoffSumBarrierEvent τ f k := by
          exact mem_birkhoffSumBarrierVisitTimes_iff.mp hj
        have hj_lt_n : j < n := lt_trans hj_props.1 hi_lt_n
        have hj_ne : j ≠ i := Nat.ne_of_lt hj_props.1
        exact Finset.mem_erase.mpr
          ⟨hj_ne, mem_birkhoffSumBarrierVisitTimes_iff.mpr ⟨hj_lt_n, hj_props.2⟩⟩
      · intro hj
        rcases Finset.mem_erase.mp hj with ⟨hj_ne, hj_mem_visits⟩
        have hj_props : j < n ∧ τ^[j] ω ∈ birkhoffSumBarrierEvent τ f k := by
          exact mem_birkhoffSumBarrierVisitTimes_iff.mp hj_mem_visits
        have hj_le_i : j ≤ i := Finset.le_max' visits j hj_mem_visits
        have hj_lt_i : j < i := lt_of_le_of_ne hj_le_i hj_ne
        exact mem_birkhoffSumBarrierVisitTimes_iff.mpr ⟨hj_lt_i, hj_props.2⟩
    have hcard_nat :
        (birkhoffSumBarrierVisitTimes τ f k n ω).card =
          (birkhoffSumBarrierVisitTimes τ f k i ω).card + 1 := by
      calc
        visits.card = (visits.erase i).card + 1 := (Finset.card_erase_add_one hi_mem).symm
        _ = (birkhoffSumBarrierVisitTimes τ f k i ω).card + 1 := by rw [← hprev_eq]
    have hcard_real :
        ((birkhoffSumBarrierVisitTimes τ f k n ω).card : ℝ) =
          ((birkhoffSumBarrierVisitTimes τ f k i ω).card : ℝ) + 1 := by
      rw [hcard_nat, Nat.cast_add, Nat.cast_one]
    have hih :
        L + ε * (birkhoffSumBarrierVisitTimes τ f k i ω).card ≤ S i := by
      simpa [S, ε] using ih i hi_lt_n
    have hi_barrier' := (mem_birkhoffSumBarrierEvent_iff).1 hi_barrier
    have hni : 1 ≤ n - i := by
      omega
    have hgap_shift :
        ε <
          birkhoffSum τ f (n - i) (τ^[i] ω) := by
      simpa [ε] using hi_barrier' (n - i) hni
    have hshift :
        birkhoffSum τ f (n - i) (τ^[i] ω) =
          S n - S i := by
      simpa [S, Nat.add_sub_of_le hi_lt_n.le] using birkhoffSum_iterate_eq_sub τ f i (n - i) ω
    have hgap : ε < S n - S i := by
      rw [← hshift]
      exact hgap_shift
    rw [hcard_real]
    have hstep :
        L + ε * (((birkhoffSumBarrierVisitTimes τ f k i ω).card : ℝ) + 1) < S n := by
      calc
        L + ε * (((birkhoffSumBarrierVisitTimes τ f k i ω).card : ℝ) + 1)
            = (L + ε * (birkhoffSumBarrierVisitTimes τ f k i ω).card) + ε := by ring
        _ ≤ S i + ε := by gcongr
        _ < S n := by linarith
    exact le_of_lt hstep
  · have hEmpty : birkhoffSumBarrierVisitTimes τ f k n ω = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hVisits
    -- if there is no barrier visit before `n`, the estimate reduces to the global
    -- lower bound `L ≤ S n`.
    rw [hEmpty, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    simpa [S] using hL n

/-- If `L` bounds all orbit partial sums below, then at time `n + 1` the Birkhoff
average is bounded below by `L / (n + 1)` plus the barrier threshold times the average
of the barrier indicator. -/
lemma barrierAverage_le_birkhoffAverage {ω : Ω} {L : ℝ} {k n : ℕ}
    (hL :
      ∀ m : ℕ,
        L ≤ birkhoffSum τ f m ω) :
    (((n + 1 : ℕ) : ℝ)⁻¹ * L) +
        (1 : ℝ) / (k + 1) *
          birkhoffAverage ℝ τ
            ((birkhoffSumBarrierEvent τ f k).indicator (fun _ : Ω ↦ (1 : ℝ))) (n + 1) ω ≤
      birkhoffAverage ℝ τ f (n + 1) ω := by
  let m : ℕ := n + 1
  let ε : ℝ := (1 : ℝ) / (k + 1)
  have hscaled :
      (m : ℝ)⁻¹ *
          (L + ε * (birkhoffSumBarrierVisitTimes τ f k m ω).card) ≤
        (m : ℝ)⁻¹ * birkhoffSum τ f m ω := by
    have hcount :=
      birkhoffSum_ge_barrierVisitLowerBound
        (ω := ω) (L := L) (k := k) (n := m) hL
    exact mul_le_mul_of_nonneg_left hcount (by positivity)
  -- rewrite both sides into `birkhoffAverage` normal form only once.
  have hleft :
      (m : ℝ)⁻¹ * (L + ε * (birkhoffSumBarrierVisitTimes τ f k m ω).card) =
        ((m : ℝ)⁻¹ * L) +
          ε *
            birkhoffAverage ℝ τ
              ((birkhoffSumBarrierEvent τ f k).indicator (fun _ : Ω ↦ (1 : ℝ))) m ω := by
    rw [birkhoffAverage, smul_eq_mul, birkhoffSum_barrierIndicator_eq_card]
    ring
  have hright :
      (m : ℝ)⁻¹ * birkhoffSum τ f m ω =
        birkhoffAverage ℝ τ f m ω := by
    rw [birkhoffAverage, smul_eq_mul]
  rw [hleft, hright] at hscaled
  simpa [m, ε] using hscaled
