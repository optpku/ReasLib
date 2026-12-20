/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.EnvironmentConductance
public import ReasLib.Probability.RandomWalk.IntegerPath
public import ReasLib.Probability.RandomWalk.EffectiveResistance

import ReasLib.Probability.Kernel.MatrixAction
import ReasLib.Probability.Process.FirstHit
import ReasLib.Probability.Process.Filtration
import ReasLib.Probability.Process.FuturePath
import ReasLib.Probability.Process.Markov.EntranceLaw
import ReasLib.Probability.Process.Markov.Communication
import ReasLib.Probability.Process.Markov.FutureLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solomon's resistance criterion for walks in an environment

For a nearest-neighbor walk on `ℤ` in a fixed elliptic environment, the effective
resistance from zero to infinity is the parallel combination of the two directional
resistance series. If both series diverge, the walk is recurrent and its liminf and
limsup are almost surely `-∞` and `+∞`. If at least one series is finite, the walk
escapes to one end almost surely. The probability of escape towards either end is
the resistance of the opposite ray divided by the sum of the two ray resistances,
with probability one when the opposite ray has infinite resistance.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

/-- The directional series ratio is the numerator divided by the sum of the series when
the numerator is finite, and equals one when the numerator is infinite. -/
@[expose] def solomonDirectionalSeriesRatio (toward away : ℝ≥0∞) : ℝ≥0∞ :=
  if toward = ∞ then 1 else toward / (away + toward)

/-- When the series in the chosen direction is finite, Solomon's directional ratio is the usual
`ℝ≥0∞` quotient. -/
theorem solomonDirectionalSeriesRatio_eq_div {toward away : ℝ≥0∞} (htoward : toward < ∞) :
    solomonDirectionalSeriesRatio toward away = toward / (away + toward) := by
  simp [solomonDirectionalSeriesRatio, htoward.ne]

/-- When the series in the chosen direction is infinite, the infinite-numerator convention makes the
directional ratio equal to `1`. -/
@[simp]
theorem solomonDirectionalSeriesRatio_eq_one {toward away : ℝ≥0∞} (htoward : toward = ∞) :
    solomonDirectionalSeriesRatio toward away = 1 := by
  simp [solomonDirectionalSeriesRatio, htoward]

/-- The sum of the first `N + 1` terms of the left resistance series. -/
private def randomEnvironmentLeftPrefixSum (W : RandomEnvironment) (N : ℕ) : ℝ≥0∞ :=
  Finset.sum (Finset.range (N + 1)) (fun i ↦ randomEnvironmentLeftSeriesTerm W i)

/-- The sum of the first `N + 1` terms of the right resistance series. -/
private def randomEnvironmentRightPrefixSum (W : RandomEnvironment) (N : ℕ) : ℝ≥0∞ :=
  Finset.sum (Finset.range (N + 1)) (fun i ↦ randomEnvironmentRightSeriesTerm W i)

/-- The finite symmetric-corridor left-exit ratio uses the right prefix
sum over the total prefix resistance. -/
private def randomEnvironmentLeftExitPrefixRatio (W : RandomEnvironment) (N : ℕ) : ℝ :=
  (randomEnvironmentRightPrefixSum W N).toReal /
    ((randomEnvironmentLeftPrefixSum W N).toReal + (randomEnvironmentRightPrefixSum W N).toReal)

/-- The finite symmetric-corridor right-exit ratio uses the left prefix
sum over the total prefix resistance. -/
private def randomEnvironmentRightExitPrefixRatio (W : RandomEnvironment) (N : ℕ) : ℝ :=
  (randomEnvironmentLeftPrefixSum W N).toReal /
    ((randomEnvironmentLeftPrefixSum W N).toReal + (randomEnvironmentRightPrefixSum W N).toReal)

variable {Ω : Type u} [MeasurableSpace Ω]

variable (W : RandomEnvironment) (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
variable [IsMarkovProcessRealization
  (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]

/-- Under `P x`, the realized chain starts at the deterministic state
`x` almost surely. -/
private theorem initialState_ae_eq_start_local
    {E : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X] (x : E) :
    ∀ᵐ ω ∂(P x : Measure Ω), X 0 ω = x := by
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  have hMeas : MeasurableSet {ω | X 0 ω = x} := by
    rw [show {ω | X 0 ω = x} = X 0 ⁻¹' ({x} : Set E) by
      ext ω
      simp]
    exact hReal.measurable_process 0 (MeasurableSet.singleton x)
  -- Proof comment: the realization owner identifies the initial law with `dirac x`, so the
  -- time-`0` coordinate is almost surely pinned to `x`.
  exact (mem_ae_iff_prob_eq_one hMeas).2 <| by
    rw [show {ω | X 0 ω = x} = X 0 ⁻¹' ({x} : Set E) by
      ext ω
      simp]
    exact hReal.initial_singleton x

/-- If the realized trajectory starts outside `A`, then the first hit
searched from time `0` agrees with the first hit searched from time `1`. -/
private theorem hittingAfter_zero_eq_one_of_not_mem_initial_local
    {E : Type*} [MeasurableSpace E] {X : ℕ → Ω → E} {A : Set E} {ω : Ω}
    (h0 : X 0 ω ∉ A) :
    hittingAfter X A 0 ω = hittingAfter X A 1 ω := by
  -- Proof comment: monotonicity gives one inequality immediately, and `h0` rules out a time-`0`
  -- hit for the converse direction.
  refine le_antisymm (hittingAfter_apply_mono (u := X) (s := A) (ω := ω) (by simp)) ?_
  by_cases htop : hittingAfter X A 0 ω = ⊤
  · have hle :
        hittingAfter X A 0 ω ≤ hittingAfter X A 1 ω :=
      hittingAfter_apply_mono (u := X) (s := A) (ω := ω) (by simp)
    simpa [htop] using hle
  · lift hittingAfter X A 0 ω to ℕ using htop with n hn
    have hn_ne_top : hittingAfter X A 0 ω ≠ ⊤ := by
      rw [← hn]
      simp
    have hidx : (hittingAfter X A 0 ω).untopA = n := by
      rw [← hn, WithTop.untopA_eq_untop (by simp)]
      exact (WithTop.untop_eq_iff (by simp)).2 rfl
    have hmem : X n ω ∈ A := by
      simpa [hidx] using
        hittingAfter_mem_set_of_ne_top (u := X) (s := A) (n := 0) (ω := ω) hn_ne_top
    have hn_pos : 1 ≤ n := by
      by_contra hn_pos
      have hn_zero : n = 0 := by omega
      exact h0 (hn_zero ▸ hmem)
    -- Proof comment: once the first finite hit occurs at some `n ≥ 1`, the search from time `1`
    -- also stops by time `n`.
    simpa [hn] using
      hittingAfter_le_of_mem (u := X) (s := A) (n := 1) (ω := ω) hn_pos hmem

/-- Away from a two-point boundary, the positive-time boundary-hit event
is exactly the first-hit event defining `F_A`. -/
private theorem boundaryHitDistribution_eq_F_A_of_not_mem_boundary
    {E : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    {a b x : E} (hx : x ∉ ({a, b} : Set E)) :
    ((P x : Measure Ω)
      {ω | hittingAfter X ({a, b} : Set E) 1 ω < ⊤ ∧
          stoppedValue X (hittingAfter X ({a, b} : Set E) 1) ω = b}).toReal =
      F_A P X ({a} : Set E) x b := by
  let μ : Measure Ω := (P x : Measure Ω)
  have hboundary : ({a, b} : Set E) = insert b ({a} : Set E) := by
    ext y
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_left_comm, or_comm]
  have hEventAE :
      {ω | hittingAfter X ({a, b} : Set E) 1 ω < ⊤ ∧
          stoppedValue X (hittingAfter X ({a, b} : Set E) 1) ω = b} =ᵐ[μ]
        {ω | hittingAfter X (insert b ({a} : Set E)) 0 ω < ⊤ ∧
            stoppedValue X (hittingAfter X (insert b ({a} : Set E)) 0) ω = b} := by
    have hstart : ∀ᵐ ω ∂μ, X 0 ω = x :=
      initialState_ae_eq_start_local (p := p) (P := P) (X := X) x
    filter_upwards [hstart] with ω hω
    have hx0 : X 0 ω ∉ ({a, b} : Set E) := by
      simpa [hω] using hx
    have hτeq :
        hittingAfter X ({a, b} : Set E) 0 ω =
          hittingAfter X ({a, b} : Set E) 1 ω :=
      hittingAfter_zero_eq_one_of_not_mem_initial_local hx0
    have hτeq' :
        hittingAfter X (insert b ({a} : Set E)) 0 ω =
          hittingAfter X (insert b ({a} : Set E)) 1 ω := by
      simpa [hboundary] using hτeq
    have hleft :
        ({ω | hittingAfter X ({a, b} : Set E) 1 ω < ⊤ ∧
            stoppedValue X (hittingAfter X ({a, b} : Set E) 1) ω = b} : Set Ω) ω ↔
          ({ω | hittingAfter X (insert b ({a} : Set E)) 1 ω < ⊤ ∧
              stoppedValue X (hittingAfter X (insert b ({a} : Set E)) 1) ω = b} :
            Set Ω) ω := by
      simpa [hboundary]
    have hright :
        ({ω | hittingAfter X (insert b ({a} : Set E)) 1 ω < ⊤ ∧
            stoppedValue X (hittingAfter X (insert b ({a} : Set E)) 1) ω = b} :
          Set Ω) ω ↔
          ({ω | hittingAfter X (insert b ({a} : Set E)) 0 ω < ⊤ ∧
              stoppedValue X (hittingAfter X (insert b ({a} : Set E)) 0) ω = b} :
            Set Ω) ω := by
      have hstopEq :
          stoppedValue X (hittingAfter X (insert b ({a} : Set E)) 0) ω =
            stoppedValue X (hittingAfter X (insert b ({a} : Set E)) 1) ω := by
        rw [stoppedValue, hτeq']
        rfl
      constructor
      · rintro ⟨hfin, hstop⟩
        refine ⟨?_, ?_⟩
        · simpa [hτeq'] using hfin
        · exact hstopEq.trans hstop
      · rintro ⟨hfin, hstop⟩
        refine ⟨?_, ?_⟩
        · simpa [hτeq'] using hfin
        · exact hstopEq.symm.trans hstop
    -- Proof comment: away from the boundary, the positive-time event is the same as the
    -- time-`0` first-hit event defining `F_A`.
    exact propext (hleft.trans hright)
  rw [measure_congr hEventAE]
  suffices
      (μ
        {ω | hittingAfter X (insert b ({a} : Set E)) 0 ω < ⊤ ∧
            stoppedValue X (hittingAfter X (insert b ({a} : Set E)) 0) ω = b}).toReal =
        F_A P X ({a} : Set E) x b by
    simpa [hboundary] using this
  rfl

/-- The canonical path-law kernel of a realization started from `x`
is the push-forward of `P x` along the full path map. -/
private def realizationPathKernel
    {E : Type*} [Countable E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E} :
    Kernel E (ℕ → E) :=
  Kernel.ofFunOfCountable fun x ↦
    (P x : Measure Ω).map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω)

/-- Each row of the local path-law kernel is the pushforward of the
start law along the full realized trajectory. -/
@[simp] private theorem realizationPathKernel_apply
    {E : Type*} [Countable E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    (x : E) :
    realizationPathKernel (P := P) (X := X) x =
      (P x : Measure Ω).map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω) := rfl

/-- The time-`n` marginal of the local path-law kernel is the original
`n`-step transition row. -/
private theorem realizationPathKernel_transition
    {E : Type*} [Countable E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (x : E) (n : ℕ) :
    transitionKernel (realizationPathKernel (P := P) (X := X)) n x =
      (discreteMatrixKernel p ^ n) x := by
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  -- Proof comment: read the time-`n` coordinate of the pushed-forward path law and then use the
  -- realization field `transition_eq`.
  rw [transitionKernel_apply]
  change
    Measure.map (fun ξ : ℕ → E ↦ ξ n)
      ((P x : Measure Ω).map (fun ω : Ω ↦ fun m : ℕ ↦ X m ω)) =
        (discreteMatrixKernel p ^ n) x
  rw [Measure.map_map]
  · simpa using! hReal.transition_eq x n
  · exact measurable_pi_apply n
  · refine measurable_pi_iff.2 fun m ↦ ?_
    exact hReal.measurable_process m

/-- The local path-law kernel turns the realization into a
time-homogeneous Markov process on path space. -/
private theorem realizationPathKernel_isTimeHomogeneousMarkovProcess
    {E : Type*} [Countable E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X] :
    IsTimeHomogeneousMarkovProcess X P (realizationPathKernel (P := P) (X := X)) := by
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  refine
    { measurable_process := hReal.measurable_process
      initial_state := ?_
      path_law := ?_
      markov_property := ?_ }
  · intro x
    -- Proof comment: the initial state is already pinned by the realization owner.
    exact hReal.initial_singleton x
  · intro x
    rfl
  · intro x A hA s t
    -- Proof comment: rewrite the path-kernel transition back to the original realization
    -- transition kernel before applying the existing Markov property.
    refine (hReal.markov_property x hA s t).trans ?_
    filter_upwards with ω
    rw [realizationPathKernel_transition (p := p) (P := P) (X := X) (x := X s ω) t]

/-- Finite prefix avoidance of a boundary set is measurable on path
space. -/
private theorem avoidBeforePathEvent_measurable
    {E : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (B : Set E) :
    ∀ n : ℕ, MeasurableSet {ξ : ℕ → E | ∀ m < n, ξ m ∉ B}
  | 0 => by
      simp
  | n + 1 => by
      have hEq :
          {ξ : ℕ → E | ∀ m < n + 1, ξ m ∉ B} =
            {ξ : ℕ → E | ∀ m < n, ξ m ∉ B} ∩ {ξ : ℕ → E | ξ n ∉ B} := by
        ext ξ
        constructor
        · intro hξ
          refine ⟨?_, ?_⟩
          · intro m hm
            exact hξ m (Nat.lt_succ_of_lt hm)
          · exact hξ n (Nat.lt_succ_self n)
        · intro hξ m hm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
          · exact hξ.1 m hm
          · exact hξ.2
      -- Proof comment: split the length-`n + 1` avoidance condition into the previous prefix and
      -- the single coordinate constraint at time `n`.
      rw [hEq]
      refine (avoidBeforePathEvent_measurable B n).inter ?_
      change MeasurableSet (((fun ξ : ℕ → E ↦ ξ n) ⁻¹' Bᶜ))
      exact
        (measurable_pi_apply n)
          (by simpa using (MeasurableSet.of_discrete : MeasurableSet B))

/-- On path space, hitting `insert b A` first at the distinguished
state `b` means reaching `b` after avoiding the whole boundary beforehand. -/
private def firstHitPathEvent
    {E : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (A : Set E) (b : E) : Set (ℕ → E) :=
  {ξ | ∃ n : ℕ, ξ n = b ∧ ∀ m < n, ξ m ∉ insert b A}

/-- The path-space first-hit event for `b` before `A` is measurable. -/
private theorem firstHitPathEvent_measurable
    {E : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (A : Set E) (b : E) :
    MeasurableSet (firstHitPathEvent A b) := by
  have hEq :
      firstHitPathEvent A b =
        ⋃ n : ℕ,
          ({ξ : ℕ → E | ξ n = b} ∩ {ξ : ℕ → E | ∀ m < n, ξ m ∉ insert b A}) := by
    ext ξ
    simp [firstHitPathEvent]
  rw [hEq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  refine
    (show MeasurableSet {ξ : ℕ → E | ξ n = b} from by
      change MeasurableSet (((fun ξ : ℕ → E ↦ ξ n) ⁻¹' ({b} : Set E)))
      exact (measurable_pi_apply n) (MeasurableSet.singleton b)).inter ?_
  exact avoidBeforePathEvent_measurable (insert b A) n

/-- The first-hit event at `b` is equivalent to an explicit witness
time where the path first reaches `b` while avoiding the whole boundary earlier. -/
private theorem firstHitEvent_iff_exists
    {E Ω' : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E] [MeasurableSpace Ω']
    (u : ℕ → Ω' → E) (A : Set E) (b : E) (ω : Ω') :
    (hittingAfter u (insert b A) 0 ω < ⊤ ∧
        stoppedValue u (hittingAfter u (insert b A) 0) ω = b) ↔
      ∃ n : ℕ, u n ω = b ∧ ∀ m < n, u m ω ∉ insert b A := by
  let s : Set E := insert b A
  constructor
  · rintro ⟨hfin, hstop⟩
    have hne_top : hittingAfter u s 0 ω ≠ ⊤ := ne_of_lt hfin
    lift hittingAfter u s 0 ω to ℕ using hne_top with n hn
    have hidx : (hittingAfter u s 0 ω).untopA = n := by
      rw [← hn, WithTop.untopA_eq_untop (by simp)]
      exact (WithTop.untop_eq_iff (by simp)).2 rfl
    have hnb : u n ω = b := by
      -- Proof comment: after naming the finite hitting time, the stopped value is exactly the
      -- coordinate `u n ω`, and the event says that value equals `b`.
      change stoppedValue u (hittingAfter u s 0) ω = b at hstop
      rw [stoppedValue, hidx] at hstop
      exact hstop
    refine ⟨n, hnb, ?_⟩
    intro m hm
    have hm_lt_hit : (m : ℕ∞) < hittingAfter u s 0 ω := by
      have hm_top : (m : ℕ∞) < (n : ℕ∞) := by
        simpa using hm
      rw [← hn]
      exact hm_top
    -- Proof comment: every strictly earlier time stays outside the full boundary `insert b A`.
    exact
      notMem_of_lt_hittingAfter (u := u) (s := s) (n := 0) (ω := ω) (k := m) hm_lt_hit
        (by simp)
  · rintro ⟨n, hnb, havoid⟩
    have hhit_le_n :
        hittingAfter u s 0 ω ≤ n :=
      hittingAfter_le_of_mem (u := u) (s := s) (n := 0) (i := n) (ω := ω) (by simp) <| by
        simp [s, hnb]
    have hne_top : hittingAfter u s 0 ω ≠ ⊤ := by
      intro htop
      simpa [htop] using hhit_le_n
    lift hittingAfter u s 0 ω to ℕ using hne_top with t ht
    have hidx : (hittingAfter u s 0 ω).untopA = t := by
      rw [← ht, WithTop.untopA_eq_untop (by simp)]
      exact (WithTop.untop_eq_iff (by simp)).2 rfl
    have htn : t ≤ n := by
      simpa using hhit_le_n
    have hne_top0 : hittingAfter u s 0 ω ≠ ⊤ := by
      intro htop
      have ht_top : (t : ℕ∞) = ⊤ := ht.trans htop
      simpa using ht_top
    have ht_mem : u t ω ∈ s := by
      simpa [hidx] using
        hittingAfter_mem_set_of_ne_top (u := u) (s := s) (n := 0) (ω := ω) hne_top0
    have hnot_lt : ¬ t < n := by
      intro hlt
      exact (havoid t hlt) ht_mem
    have htn_eq : t = n := le_antisymm htn (not_lt.mp hnot_lt)
    have hltop : hittingAfter u s 0 ω < ⊤ := lt_top_iff_ne_top.mpr hne_top0
    refine ⟨hltop, ?_⟩
    -- Proof comment: the first boundary hit cannot occur before the witness time `n`, so the
    -- stopped value is exactly the prescribed state `b`.
    rw [stoppedValue, hidx, htn_eq]
    exact hnb

/-- Evaluating the realized path on the path-space first-hit event
recovers the original `F_A` first-hit event. -/
private theorem path_mem_firstHitPathEvent_iff
    {E Ω' : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E] [MeasurableSpace Ω']
    (u : ℕ → Ω' → E) (A : Set E) (b : E) (ω : Ω') :
    (fun n : ℕ ↦ u n ω) ∈ firstHitPathEvent A b ↔
      (hittingAfter u (insert b A) 0 ω < ⊤ ∧
        stoppedValue u (hittingAfter u (insert b A) 0) ω = b) := by
  simpa [firstHitPathEvent, Set.mem_ofPred_eq] using
    (firstHitEvent_iff_exists u A b ω).symm

/-- If the start state already lies outside `insert b A`, then the
first-hit event from time `0` is exactly the first-hit path event of the shifted future path. -/
private theorem futurePath_mem_firstHitPathEvent_iff
    {E Ω' : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E] [MeasurableSpace Ω']
    (u : ℕ → Ω' → E) (A : Set E) (b : E) {ω : Ω'}
    (hstart : u 0 ω ∉ insert b A) :
    futurePath u 1 ω ∈ firstHitPathEvent A b ↔
      (hittingAfter u (insert b A) 0 ω < ⊤ ∧
        stoppedValue u (hittingAfter u (insert b A) 0) ω = b) := by
  rw [show
      (hittingAfter u (insert b A) 0 ω < ⊤ ∧
        stoppedValue u (hittingAfter u (insert b A) 0) ω = b) ↔
      ∃ n : ℕ, u n ω = b ∧ ∀ m < n, u m ω ∉ insert b A from
        firstHitEvent_iff_exists u A b ω]
  constructor
  · rintro ⟨n, hnb, havoid⟩
    refine ⟨n + 1, ?_, ?_⟩
    · simpa [futurePath, Nat.add_comm] using hnb
    · intro m hm
      cases m with
      | zero =>
          simpa using hstart
      | succ m =>
          have hm_lt : m < n := by
            simpa using hm
          simpa [futurePath, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using havoid m hm_lt
  · rintro ⟨n, hnb, havoid⟩
    have hn_ne_zero : n ≠ 0 := by
      intro hn0
      exact hstart <| by simpa [hn0] using Or.inl hnb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne_zero
    refine ⟨k, ?_, ?_⟩
    · simpa [futurePath, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hnb
    · intro m hm
      have hm' : m + 1 < k + 1 := Nat.succ_lt_succ hm
      simpa [futurePath, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using havoid (m + 1) hm'

/-- Under the start law `P y`, the shifted future-path hit indicator
averages against the one-step kernel through the local path-law kernel. -/
private theorem futurePathHit_real_eq_pathKernelAverage
    {E : Type*} [Countable E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (B : Set (ℕ → E)) (hB : MeasurableSet B) (y : E) :
    (P y : Measure Ω).real ((futurePath X 1) ⁻¹' B) =
      ∫ z, (realizationPathKernel (P := P) (X := X) z).real B
        ∂((discreteMatrixKernel p) y) := by
  let μ : Measure Ω := (P y : Measure Ω)
  let futureIndicator : Ω → ℝ := fun ω ↦ Set.indicator B (fun _ ↦ (1 : ℝ)) (futurePath X 1 ω)
  let rowMass : E → ℝ := fun z ↦
    (realizationPathKernel (P := P) (X := X) z).real B
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  have hfuture_meas : Measurable futureIndicator := by
    -- Proof comment: compose the measurable path-event indicator with the measurable one-step
    -- shifted future-path map.
    exact (Measurable.indicator measurable_const hB).comp <|
      measurable_futurePath X hReal.measurable_process 1
  have hfuture_int : Integrable futureIndicator μ := by
    -- Proof comment: the future-path indicator takes only the values `0` and `1`.
    refine Integrable.of_bound hfuture_meas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : futurePath X 1 ω ∈ B
      · simp [futureIndicator, hω]
      · simp [futureIndicator, hω]
  have hgenerated_le :
      generatedFiltrationSpace X 1 ≤ ‹MeasurableSpace Ω› :=
    generatedFiltrationSpace_le_ambient X hReal.measurable_process 1
  have hcondAE :
      MeasureTheory.condExp (m := generatedFiltrationSpace X 1) μ futureIndicator =ᵐ[μ]
        fun ω ↦ rowMass (X 1 ω) := by
    let g : (ℕ → E) → ℝ := fun ξ ↦ Set.indicator B (fun _ ↦ (1 : ℝ)) ξ
    have hg_meas : Measurable g := by
      -- Proof comment: `g` is the measurable indicator of the path event `B`.
      exact Measurable.indicator measurable_const hB
    have hg_bdd : Bornology.IsBounded (Set.range g) := by
      -- Proof comment: an indicator only takes the values `0` and `1`.
      simpa [g] using isBounded_range_indicator_one B
    let κ := realizationPathKernel (P := P) (X := X)
    have hMarkov : IsTimeHomogeneousMarkovProcess X P κ :=
      realizationPathKernel_isTimeHomogeneousMarkovProcess (p := p) (P := P) (X := X)
    have hOrdered : HasOrderedFutureFormula X P κ :=
      IsTimeHomogeneousMarkovProcess.orderedFutureFormula X P κ
        (fun {u v} _ ↦ v - u)
        (fun h ↦ Nat.sub_add_cancel h)
        Nat.zero_le (hMarkov := hMarkov)
    have hFuture := hOrdered.toFuturePathFormula X P κ hMarkov.measurable_process
    have hAE := hFuture hg_meas hg_bdd 1 y (Nat.zero_le 1)
    filter_upwards [hAE] with ω hω
    simpa [g, futureIndicator, rowMass, κ, μ, MeasureTheory.integral_indicator_one, hB]
      using hω
  have hfutureIntegral :
      ∫ ω, futureIndicator ω ∂μ = ∫ ω, rowMass (X 1 ω) ∂μ := by
    -- Proof comment: integrate the conditional-expectation identity over the ambient start law.
    calc
      ∫ ω, futureIndicator ω ∂μ
          = ∫ ω,
              MeasureTheory.condExp (m := generatedFiltrationSpace X 1) μ futureIndicator ω
              ∂μ := by
                symm
                exact integral_condExp hgenerated_le
      _ = ∫ ω, rowMass (X 1 ω) ∂μ := by
            exact integral_congr_ae hcondAE
  have htransitionIntegral :
      ∫ ω, rowMass (X 1 ω) ∂μ = ∫ z, rowMass z ∂((discreteMatrixKernel p) y) := by
    -- Proof comment: the time-`1` marginal of the realization is the one-step transition row.
    calc
      ∫ ω, rowMass (X 1 ω) ∂μ = ∫ z, rowMass z ∂((P y : Measure Ω).map (X 1)) := by
            simpa [μ] using
              (MeasureTheory.integral_map
                (μ := (P y : Measure Ω))
                (φ := X 1)
                (f := rowMass)
                (hReal.measurable_process 1).aemeasurable
                (Measurable.of_discrete.aestronglyMeasurable)).symm
      _ = ∫ z, rowMass z ∂((discreteMatrixKernel p ^ 1) y) := by
            rw [hReal.transition_eq y 1]
      _ = ∫ z, rowMass z ∂((discreteMatrixKernel p) y) := by
            simp
  -- Proof comment: rewrite the shifted-path mass as an indicator integral, then pass it through
  -- the conditional-expectation bridge and the time-`1` marginal identity.
  calc
    (P y : Measure Ω).real ((futurePath X 1) ⁻¹' B)
        = ∫ ω, futureIndicator ω ∂μ := by
            symm
            simpa [μ, futureIndicator] using!
              (MeasureTheory.integral_indicator_one
                (μ := μ)
                (s := (futurePath X 1) ⁻¹' B)
                ((measurable_futurePath X hReal.measurable_process 1) hB))
    _ = ∫ ω, rowMass (X 1 ω) ∂μ := hfutureIntegral
    _ = ∫ z, rowMass z ∂((discreteMatrixKernel p) y) := htransitionIntegral

/-- Every path-kernel row mass of the first-hit path event is exactly
the corresponding first-hit probability `F_A`. -/
private theorem realizationPathKernel_real_firstHitPathEvent_eq_F_A
    {E : Type*} [Countable E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    (A : Set E) (b z : E) :
    (realizationPathKernel (P := P) (X := X) z).real (firstHitPathEvent A b) =
      F_A P X A z b := by
  let path : Ω → ℕ → E := fun ω n ↦ X n ω
  have hpath_meas : Measurable path := by
    -- Proof comment: the full realized path map is measurable coordinatewise.
    refine measurable_pi_iff.2 fun n ↦ ?_
    let hReal :
        IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
    exact hReal.measurable_process n
  have hpreimage :
      path ⁻¹' firstHitPathEvent A b =
        {ω |
          hittingAfter X (insert b A) 0 ω < ⊤ ∧
            stoppedValue X (hittingAfter X (insert b A) 0) ω = b} := by
    ext ω
    -- Proof comment: pulling the path-space event back along the realized path recovers the
    -- source-side first-hit event at time `0`.
    simpa [path] using (path_mem_firstHitPathEvent_iff X A b ω)
  calc
    (realizationPathKernel (P := P) (X := X) z).real (firstHitPathEvent A b)
        = (((P z : Measure Ω).map path).real (firstHitPathEvent A b)) := by
            rfl
    _ = (P z : Measure Ω).real (path ⁻¹' firstHitPathEvent A b) := by
          simpa using!
            (MeasureTheory.map_measureReal_apply hpath_meas
              (firstHitPathEvent_measurable A b))
    _ = (P z : Measure Ω).real
          {ω | hittingAfter X (insert b A) 0 ω < ⊤ ∧
            stoppedValue X (hittingAfter X (insert b A) 0) ω = b} := by
          rw [hpreimage]
    _ = F_A P X A z b := by
          rfl

/-- Away from the boundary `insert b A`, the first-hit probability
surface `z ↦ F_A P X A z b` is the one-step average of its future values. -/
private theorem F_A_average_eq_outside_insert_boundary
    {E : Type*} [Countable E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    {A : Set E} {b y : E} (hy : y ∉ insert b A) :
    F_A P X A y b =
      ∫ z, F_A P X A z b ∂((discreteMatrixKernel p) y) := by
  let μ : Measure Ω := (P y : Measure Ω)
  let B : Set (ℕ → E) := firstHitPathEvent A b
  have hB : MeasurableSet B := firstHitPathEvent_measurable A b
  have hEventAE :
      {ω | hittingAfter X (insert b A) 0 ω < ⊤ ∧
          stoppedValue X (hittingAfter X (insert b A) 0) ω = b} =ᵐ[μ]
        ((futurePath X 1) ⁻¹' B) := by
    have hstart : ∀ᵐ ω ∂μ, X 0 ω = y :=
      initialState_ae_eq_start_local (p := p) (P := P) (X := X) y
    filter_upwards [hstart] with ω hω
    have hstart_out : X 0 ω ∉ insert b A := by
      simpa [hω] using hy
    -- Proof comment: away from the boundary, the time-`0` first-hit event is the one-step
    -- future-path first-hit event.
    exact propext <| (futurePath_mem_firstHitPathEvent_iff (u := X) A b hstart_out).symm
  calc
    F_A P X A y b
        = μ.real ((futurePath X 1) ⁻¹' B) := by
            calc
              F_A P X A y b
                  = μ.real
                      {ω |
                        hittingAfter X (insert b A) 0 ω < ⊤ ∧
                          stoppedValue X (hittingAfter X (insert b A) 0) ω = b} := by
                            rfl
              _ = μ.real ((futurePath X 1) ⁻¹' B) := by
                    exact MeasureTheory.measureReal_congr hEventAE
    _ = ∫ z, (realizationPathKernel (P := P) (X := X) z).real B
          ∂((discreteMatrixKernel p) y) := by
            simpa [μ] using
              futurePathHit_real_eq_pathKernelAverage (p := p) (P := P) (X := X) B hB y
    _ = ∫ z, F_A P X A z b ∂((discreteMatrixKernel p) y) := by
          refine integral_congr_ae <| Filter.Eventually.of_forall fun z ↦ ?_
          change
            (realizationPathKernel (P := P) (X := X) z).real (firstHitPathEvent A b) =
              F_A P X A z b
          exact realizationPathKernel_real_firstHitPathEvent_eq_F_A
            (p := p) (P := P) (X := X) A b z

/-- On the boundary `insert b A`, the first-hit surface `F_A` already
has the boundary datum `1` at `b` and `0` on `A`. -/
private theorem F_A_eq_boundaryDatum_on_insert_boundary
    {E : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    {A : Set E} {b x : E} (hx : x ∈ insert b A) :
    F_A P X A x b = @ite ℝ (x = b) (Classical.propDecidable _) 1 0 := by
  by_cases hxb : x = b
  · subst hxb
    let μ : Measure Ω := (P x : Measure Ω)
    let S : Set Ω := {ω | X 0 ω = x}
    have hStart : μ S = 1 := by
      have hS_meas : MeasurableSet S := by
        let hReal :
            IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X :=
          inferInstance
        simpa [S, Set.preimage] using hReal.measurable_process 0 (measurableSet_singleton x)
      exact (mem_ae_iff_prob_eq_one hS_meas).1 <| by
        simpa [S] using! (initialState_ae_eq_start_local (p := p) (P := P) (X := X) x)
    have hSubset :
        S ⊆ {ω | hittingAfter X (insert x A) 0 ω < ⊤ ∧
          stoppedValue X (hittingAfter X (insert x A) 0) ω = x} := by
      intro ω hω
      have hτ0 : hittingAfter X (insert x A) 0 ω = 0 := by
        refine le_antisymm ?_ (le_hittingAfter (u := X) (s := insert x A) (n := 0) ω)
        have hmem : X 0 ω ∈ insert x A := by
          left
          simpa [S] using hω
        exact hittingAfter_le_of_mem (u := X) (s := insert x A) (n := 0) (ω := ω) (by simp) hmem
      have hstop :
          stoppedValue X (hittingAfter X (insert x A) 0) ω = X 0 ω := by
        simp [stoppedValue, hτ0]
      constructor
      · simpa [hτ0]
      · simpa [hτ0] using hstop.trans hω
    have hEvent :
        μ {ω | hittingAfter X (insert x A) 0 ω < ⊤ ∧
          stoppedValue X (hittingAfter X (insert x A) 0) ω = x} = 1 := by
      refine le_antisymm ?_ ?_
      · calc
          μ {ω | hittingAfter X (insert x A) 0 ω < ⊤ ∧
            stoppedValue X (hittingAfter X (insert x A) 0) ω = x} ≤ μ Set.univ := by
              exact measure_mono (by intro ω hω; simp)
          _ = 1 := by simp [μ]
      · calc
          1 = μ S := hStart.symm
          _ ≤ μ {ω | hittingAfter X (insert x A) 0 ω < ⊤ ∧
            stoppedValue X (hittingAfter X (insert x A) 0) ω = x} := measure_mono hSubset
    -- Proof comment: starting at `b` forces the first boundary hit to occur immediately at `b`.
    simpa [F_A, Measure.real_def, μ] using! congrArg ENNReal.toReal hEvent
  · have hxA : x ∈ A := by
      rcases hx with rfl | hxA
      · exact False.elim (hxb rfl)
      · exact hxA
    let μ : Measure Ω := (P x : Measure Ω)
    let S : Set Ω := {ω | X 0 ω = x}
    have hSubset :
        {ω | hittingAfter X (insert b A) 0 ω < ⊤ ∧
          stoppedValue X (hittingAfter X (insert b A) 0) ω = b} ⊆ Sᶜ := by
      intro ω hω
      simp only [Set.mem_compl_iff, S]
      intro hSω
      have hτ0 : hittingAfter X (insert b A) 0 ω = 0 := by
        refine le_antisymm ?_ (le_hittingAfter (u := X) (s := insert b A) (n := 0) ω)
        have hmem : X 0 ω ∈ insert b A := by
          rw [hSω]
          exact Or.inr hxA
        exact hittingAfter_le_of_mem (u := X) (s := insert b A) (n := 0) (ω := ω) (by simp) hmem
      have hstop :
          stoppedValue X (hittingAfter X (insert b A) 0) ω = x := by
        calc
          stoppedValue X (hittingAfter X (insert b A) 0) ω = X 0 ω := by
            simp [stoppedValue, hτ0]
          _ = x := hSω
      exact hxb (hstop.symm.trans hω.2)
    have hS_meas : MeasurableSet S := by
      let hReal :
          IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X :=
        inferInstance
      simpa [S, Set.preimage] using hReal.measurable_process 0 (measurableSet_singleton x)
    have hStart : μ S = 1 := by
      exact (mem_ae_iff_prob_eq_one hS_meas).1 <| by
        simpa [S] using! (initialState_ae_eq_start_local (p := p) (P := P) (X := X) x)
    have hSComplZero : μ Sᶜ = 0 := by
      rw [measure_compl hS_meas (by rw [hStart]; simp), hStart]
      norm_num
    have hEventZero :
        μ {ω | hittingAfter X (insert b A) 0 ω < ⊤ ∧
          stoppedValue X (hittingAfter X (insert b A) 0) ω = b} = 0 := by
      exact measure_mono_null hSubset hSComplZero
    -- Proof comment: starting from `x ∈ A` with `x ≠ b`, the boundary is already hit at time
    -- `0` at the wrong point, so the first-hit event at `b` is null.
    simpa [F_A, Measure.real_def, μ, hxb] using! congrArg ENNReal.toReal hEventZero

/-- The cofinite two-ray boundary used to approximate infinity from the
origin. -/
private def randomEnvironmentTwoRayBoundary (N : ℕ) : Set ℤ :=
  Set.Iic (-((N + 1 : ℕ) : ℤ)) ∪ Set.Ici (((N + 1 : ℕ) : ℤ))

/-- The two-ray boundaries shrink monotonically as the cutoff grows. -/
private theorem randomEnvironmentTwoRayBoundary_antitone :
    Antitone randomEnvironmentTwoRayBoundary := by
  intro M N hMN x hx
  rcases hx with hx | hx
  · -- Proof comment: the left boundary moves further left when the cutoff increases.
    left
    have hbound : (-((N + 1 : ℕ) : ℤ)) ≤ -((M + 1 : ℕ) : ℤ) := by
      omega
    exact le_trans hx hbound
  · -- Proof comment: the right boundary moves further right when the cutoff increases.
    right
    have hbound : (((M + 1 : ℕ) : ℤ)) ≤ ((N + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.succ_le_succ hMN
    exact le_trans hbound hx

/-- Each two-ray boundary has finite complement. -/
private theorem randomEnvironmentTwoRayBoundary_compl_finite (N : ℕ) :
    (randomEnvironmentTwoRayBoundary N)ᶜ.Finite := by
  -- Proof comment: outside the two rays, only the finite interval
  -- `(-(N + 1), N + 1)` remains.
  have hcompl :
      (randomEnvironmentTwoRayBoundary N)ᶜ =
        Set.Ioo (-((N + 1 : ℕ) : ℤ)) (((N + 1 : ℕ) : ℤ)) := by
    ext x
    simp [randomEnvironmentTwoRayBoundary]
  rw [hcompl]
  simpa using
    (Set.finite_Ioo (-((N + 1 : ℕ) : ℤ)) (((N + 1 : ℕ) : ℤ)))

/-- The base point `0` lies outside every two-ray boundary. -/
private theorem zero_not_mem_randomEnvironmentTwoRayBoundary (N : ℕ) :
    (0 : ℤ) ∉ randomEnvironmentTwoRayBoundary N := by
  -- Proof comment: the boundary starts at `±(N + 1)`, so it never contains `0`.
  simp [randomEnvironmentTwoRayBoundary]
  omega

/-- The cofinite two-ray boundaries decrease to the empty set. -/
private theorem randomEnvironmentTwoRayBoundary_decreasesTo_empty :
    Set.DecreasesTo randomEnvironmentTwoRayBoundary (∅ : Set ℤ) := by
  refine ⟨randomEnvironmentTwoRayBoundary_antitone, ?_⟩
  ext x
  constructor
  · intro hx
    -- Proof comment: choosing the cutoff `N = |x|` traps `x` strictly inside the interval
    -- `(-(|x| + 1), |x| + 1)`, so `x` cannot lie in every two-ray boundary.
    have hxAbs : x ∈ randomEnvironmentTwoRayBoundary (Int.natAbs x) :=
      Set.mem_iInter.mp hx (Int.natAbs x)
    simp [randomEnvironmentTwoRayBoundary] at hxAbs
    rcases hxAbs with hxAbs | hxAbs
    · have hlower : -((Int.natAbs x : ℤ)) ≤ x := by
        simpa [Int.natCast_natAbs] using (neg_abs_le x)
      have hxAbs' : x + (Int.natAbs x : ℤ) ≤ -1 := by
        simpa [Int.natCast_natAbs] using hxAbs
      omega
    · have hupper : x ≤ (Int.natAbs x : ℤ) := by
        simpa [Int.natCast_natAbs] using (le_abs_self x)
      have hxAbs' : (Int.natAbs x : ℤ) + 1 ≤ x := by
        simpa [Int.natCast_natAbs] using hxAbs
      omega
  · intro hx
    simp at hx

/-- The electrical route rewrites effective conductance to infinity as
the `iInf` of the finite-boundary conductances over the symmetric two-ray exhaustion. -/
private theorem randomEnvironment_conductance_eq_iInf_escape
    (hW : W.IsElliptic) :
    effectiveConductanceToInfinity (randomEnvironmentConductance W) P X 0 =
      conductance (randomEnvironmentConductance W) 0 *
        ⨅ N : ℕ, escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N) := by
  have hlimit_eff :
      Tendsto
          (fun N ↦
            conductance (randomEnvironmentConductance W) 0 *
              escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N))
          atTop
          (nhds (effectiveConductanceToInfinity (randomEnvironmentConductance W) P X 0)) := by
    -- Proof comment: Lemma 19.24 applies directly to the cofinite two-ray exhaustion.
    exact
      effectiveConductanceToInfinity_tendsto_of_decreasing_finite_complement
        (C := randomEnvironmentConductance W) (P := P) (X := X) (x₁ := 0)
        randomEnvironmentTwoRayBoundary_decreasesTo_empty
        randomEnvironmentTwoRayBoundary_compl_finite
        zero_not_mem_randomEnvironmentTwoRayBoundary
        (randomEnvironmentConductance_vertexWeight_lt_top (W := W) hW 0)
  have hanti :
      Antitone (fun N ↦ escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N)) := by
    intro m n hmn
    exact escapeToSetProbability_mono P X 0 (randomEnvironmentTwoRayBoundary_antitone hmn)
  have hlimit_iInf :
      Tendsto
          (fun N ↦
            conductance (randomEnvironmentConductance W) 0 *
              escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N))
          atTop
          (nhds
            (conductance (randomEnvironmentConductance W) 0 *
              ⨅ N : ℕ, escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N))) := by
    -- Proof comment: the escape probabilities decrease with the boundary, so their finite-
    -- boundary conductances converge to the corresponding `iInf`.
    exact
      ENNReal.Tendsto.const_mul
        (tendsto_atTop_iInf hanti)
        (Or.inr (randomEnvironmentConductance_vertexWeight_lt_top (W := W) hW 0).ne)
  -- Proof comment: both descriptions are limits of the same monotone two-ray exhaustion.
  exact tendsto_nhds_unique hlimit_eff hlimit_iInf

/-- A nonrecurrent state is transient because its return probability is
strictly smaller than `1`. -/
private theorem randomEnvironment_isTransientState_of_not_isRecurrentState
    {x : ℤ} (hx : ¬ IsRecurrentState P X x) :
    IsTransientState P X x := by
  have hxx_le_one : everHitsProbability P X x x ≤ 1 := by
    rw [everHitsProbability_def]
    exact measureReal_le_one
  -- Proof comment: the return probability is always at most `1`, so failure of recurrence forces
  -- strict inequality.
  rw [IsTransientState]
  by_contra hnot_transient
  have hxx_ge_one : 1 ≤ everHitsProbability P X x x := le_of_not_gt hnot_transient
  have hxx_eq_one : everHitsProbability P X x x = 1 := le_antisymm hxx_le_one hxx_ge_one
  exact hx <| by simpa [IsRecurrentState] using hxx_eq_one

/-- In the elliptic RWRE on `ℤ`, recurrence of one state forces
recurrence of every state, and failure at `0` forces transience everywhere. -/
private theorem randomEnvironment_recurrent_or_allStatesTransient
    (hW : W.IsElliptic) :
    IsRecurrentMarkovChain P X ∨ ∀ k : ℤ, IsTransientState P X k := by
  by_cases hrec0 : IsRecurrentState P X 0
  · left
    intro k
    -- Proof comment: recurrence at `0` propagates to every other state through the positive
    -- communication probabilities supplied by the monotone-path helper.
    exact
      _root_.ProbabilityTheory.IsRecurrentState.of_hit_pos
        (κ := fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n)
        (P := P) (X := X) hrec0
        (randomEnvironmentEverHitsProbability_pos (W := W) (P := P) (X := X) hW 0 k)
  · right
    intro k
    -- Proof comment: if some `k` were recurrent, the same positive communication helper would
    -- transport that recurrence back to `0`, contradicting the nonrecurrent branch assumption.
    apply randomEnvironment_isTransientState_of_not_isRecurrentState (P := P) (X := X)
    intro hk
    exact hrec0 <|
      _root_.ProbabilityTheory.IsRecurrentState.of_hit_pos
        (κ := fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n)
        (P := P) (X := X) hk
        (randomEnvironmentEverHitsProbability_pos (W := W) (P := P) (X := X) hW k 0)

/-- If at least one Solomon series is finite, then the parallel
resistance expression `((R_w^-)⁻¹ + (R_w^+)⁻¹)⁻¹` is finite. -/
private theorem randomEnvironment_parallelResistance_lt_top_of_oneSeries_lt_top
    (hW : W.IsElliptic) (hfinite : R⁻[W] < ∞ ∨ R⁺[W] < ∞) :
    ((R⁻[W])⁻¹ + (R⁺[W])⁻¹)⁻¹ < ∞ := by
  rcases hfinite with hleft | hright
  · -- Proof comment: a finite left series makes its reciprocal strictly positive, so the sum of
    -- reciprocal branch conductances is positive and its inverse is finite.
    have hsum_pos : 0 < (R⁻[W])⁻¹ + (R⁺[W])⁻¹ := by
      exact lt_of_lt_of_le ((ENNReal.inv_pos).2 hleft.ne)
        (le_add_of_nonneg_right (zero_le))
    rw [lt_top_iff_ne_top]
    exact (ENNReal.inv_ne_top).2 (ne_of_gt hsum_pos)
  · -- Proof comment: the same argument applies when the right series is the finite branch.
    have hsum_pos : 0 < (R⁻[W])⁻¹ + (R⁺[W])⁻¹ := by
      exact lt_of_lt_of_le ((ENNReal.inv_pos).2 hright.ne)
        (le_add_of_nonneg_left (zero_le))
    rw [lt_top_iff_ne_top]
    exact (ENNReal.inv_ne_top).2 (ne_of_gt hsum_pos)

/-- A nearest-neighbor integer path started at `1` that avoids `0` at
all positive times stays strictly positive forever. -/
private theorem integerPath_pos_of_startOne_and_no_zero
    (Y : ℕ → ℤ) (hstart : Y 0 = 1)
    (hstep : ∀ n : ℕ, Y (n + 1) = Y n + 1 ∨ Y (n + 1) = Y n - 1)
    (hnozero : ∀ n : ℕ, 0 < n → Y n ≠ 0) :
    ∀ n : ℕ, 0 < Y n := by
  intro n
  induction n with
  | zero =>
      -- Proof comment: the initial state is fixed to `1`.
      simpa [hstart]
  | succ n ih =>
      -- Proof comment: a positive nearest-neighbor step can only cross to the nonpositive side
      -- through `0`, which is excluded by the no-hit hypothesis.
      rcases hstep n with hright | hleft
      · omega
      · have hnonzero : Y (n + 1) ≠ 0 := hnozero (n + 1) (Nat.succ_pos _)
        omega

/-- A nearest-neighbor integer path started at `-1` that avoids `0` at
all positive times stays strictly negative forever. -/
private theorem integerPath_neg_of_startNegOne_and_no_zero
    (Y : ℕ → ℤ) (hstart : Y 0 = -1)
    (hstep : ∀ n : ℕ, Y (n + 1) = Y n + 1 ∨ Y (n + 1) = Y n - 1)
    (hnozero : ∀ n : ℕ, 0 < n → Y n ≠ 0) :
    ∀ n : ℕ, Y n < 0 := by
  intro n
  induction n with
  | zero =>
      -- Proof comment: the initial state is fixed to `-1`.
      simpa [hstart]
  | succ n ih =>
      -- Proof comment: a negative nearest-neighbor step can only cross to the nonnegative side
      -- through `0`, which is excluded by the no-hit hypothesis.
      rcases hstep n with hright | hleft
      · have hnonzero : Y (n + 1) ≠ 0 := hnozero (n + 1) (Nat.succ_pos _)
        omega
      · omega

/-- From the start state `1`, avoiding `0` at all positive times forces
the RWRE path to stay on the positive half-line almost surely. -/
theorem randomEnvironmentWalk_ae_pos_of_startOne_and_no_hit_zero
    (W : RandomEnvironment)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X] :
    ∀ᵐ ω ∂(P 1 : Measure Ω),
      (∀ n : ℕ, 0 < n → X n ω ≠ 0) → ∀ n : ℕ, 0 < X n ω := by
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X :=
    inferInstance
  have hstart :
      ∀ᵐ ω ∂(P 1 : Measure Ω), X 0 ω = 1 := by
    refine (mem_ae_iff_prob_eq_one ?_).2 ?_
    · simpa [Set.preimage] using
        hReal.measurable_process 0 (MeasurableSet.singleton 1)
    · exact hReal.initial_singleton 1
  have hstep := randomEnvironmentWalk_ae_nearestNeighbor (W := W) (P := P) (X := X) (x := 1)
  filter_upwards [hstart, hstep] with ω hstartω hstepω hnozero
  exact integerPath_pos_of_startOne_and_no_zero (fun n ↦ X n ω) hstartω hstepω hnozero

/-- From the start state `-1`, avoiding `0` at all positive times
forces the RWRE path to stay on the negative half-line almost surely. -/
theorem randomEnvironmentWalk_ae_neg_of_startNegOne_and_no_hit_zero
    (W : RandomEnvironment)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X] :
    ∀ᵐ ω ∂(P (-1) : Measure Ω),
      (∀ n : ℕ, 0 < n → X n ω ≠ 0) → ∀ n : ℕ, X n ω < 0 := by
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X :=
    inferInstance
  have hstart :
      ∀ᵐ ω ∂(P (-1) : Measure Ω), X 0 ω = -1 := by
    refine (mem_ae_iff_prob_eq_one ?_).2 ?_
    · simpa [Set.preimage] using
        hReal.measurable_process 0 (MeasurableSet.singleton (-1))
    · exact hReal.initial_singleton (-1)
  have hstep := randomEnvironmentWalk_ae_nearestNeighbor (W := W) (P := P) (X := X) (x := (-1))
  filter_upwards [hstart, hstep] with ω hstartω hstepω hnozero
  exact integerPath_neg_of_startNegOne_and_no_zero (fun n ↦ X n ω) hstartω hstepω hnozero

/-- A harmonic RWRE profile has the same conductance-weighted current
across the two edges adjacent to any interior vertex. -/
private theorem randomEnvironment_harmonicCurrent_eq
    (hW : W.IsElliptic) {u : ℤ → ℝ} {x : ℤ}
    (hu :
      u x = ∫ y, u y ∂ (discreteMatrixKernel (randomEnvironmentTransitionMatrix W)) x) :
    (randomEnvironmentEdgeConductance W (x - 1)).toReal * (u x - u (x - 1)) =
      (randomEnvironmentEdgeConductance W x).toReal * (u (x + 1) - u x) := by
  let p : ℤ → ℤ → ℝ≥0∞ := randomEnvironmentTransitionMatrix W
  let f : ℤ → ℝ := fun y ↦ (p x y).toReal * u y
  have hpair_finite : ({x - 1, x + 1} : Set ℤ).Finite := by
    simpa [Set.insert_eq_of_mem] using (Set.finite_singleton (x - 1)).insert (x + 1)
  have hnorm_support :
      Function.support (fun y : ℤ ↦ (p x y).toReal * ‖u y‖) ⊆ ({x - 1, x + 1} : Set ℤ) := by
    intro y hy
    by_cases hyLeft : y = x - 1
    · simpa [hyLeft]
    · by_cases hyRight : y = x + 1
      · simpa [hyRight]
      · have hpy : p x y = 0 := by
          simp [p, randomEnvironmentTransitionMatrix, hyLeft, hyRight]
        have : (p x y).toReal * ‖u y‖ = 0 := by simp [hpy]
        exact False.elim (hy <| by simpa [this])
  have hnorm :
      Summable (fun y : ℤ ↦ (p x y).toReal * ‖u y‖) :=
    summable_of_hasFiniteSupport (hpair_finite.subset hnorm_support)
  have hsupport : ∀ y ∉ ({x - 1, x + 1} : Finset ℤ), f y = 0 := by
    intro y hy
    have hyLeft : y ≠ x - 1 := by
      intro h
      exact hy (by simp [h])
    have hyRight : y ≠ x + 1 := by
      intro h
      exact hy (by simp [h])
    simp [f, p, randomEnvironmentTransitionMatrix, hyLeft, hyRight]
  have hu_tsum : u x = ∑' y : ℤ, f y := by
    -- Proof comment: rewrite the harmonicity hypothesis as the explicit two-neighbor row series.
    simpa [f] using
      (hu.trans <|
        integral_discreteMatrixKernel_eq_tsum p
          (randomEnvironmentTransitionMatrix_isStochastic W) u x hnorm)
  have hneq : x - 1 ≠ x + 1 := by
    omega
  have hneq' : x + 1 ≠ x - 1 := by
    omega
  have hsplit :
      ∑' y : ℤ, f y = f (x - 1) + f (x + 1) := by
    rw [tsum_eq_sum hsupport]
    simp [f, hneq, hneq']
  have hrow_ne_zero :
      conductance (randomEnvironmentConductance W) x ≠ 0 :=
    ne_of_gt (randomEnvironmentConductance_vertexWeight_pos (W := W) hW x)
  have hrow_ne_top :
      conductance (randomEnvironmentConductance W) x ≠ ∞ :=
    (randomEnvironmentConductance_vertexWeight_lt_top (W := W) hW x).ne
  have hrow_toReal_ne_zero :
      (conductance (randomEnvironmentConductance W) x).toReal ≠ 0 := by
    exact ENNReal.toReal_ne_zero.mpr ⟨hrow_ne_zero, hrow_ne_top⟩
  have hleftWeight :
      (p x (x - 1)).toReal =
        (randomEnvironmentEdgeConductance W (x - 1)).toReal /
          (conductance (randomEnvironmentConductance W) x).toReal := by
    simpa [p, conductanceTransitionMatrix_apply, randomEnvironmentConductance,
      randomEnvironmentConductance_vertexWeight, randomEnvironmentTransitionMatrix_left,
      ENNReal.toReal_div, hrow_ne_zero, hrow_ne_top, hneq] using
      congrArg ENNReal.toReal
        (randomEnvironmentTransitionMatrix_eq_conductanceTransitionMatrix hW x (x - 1))
  have hrightWeight :
      (p x (x + 1)).toReal =
        (randomEnvironmentEdgeConductance W x).toReal /
          (conductance (randomEnvironmentConductance W) x).toReal := by
    simpa [p, conductanceTransitionMatrix_apply, randomEnvironmentConductance,
      randomEnvironmentConductance_vertexWeight, randomEnvironmentTransitionMatrix_right,
      ENNReal.toReal_div, hrow_ne_zero, hrow_ne_top, hneq'] using
      congrArg ENNReal.toReal
        (randomEnvironmentTransitionMatrix_eq_conductanceTransitionMatrix hW x (x + 1))
  have hrow_toReal :
      (conductance (randomEnvironmentConductance W) x).toReal =
        (randomEnvironmentEdgeConductance W (x - 1)).toReal +
          (randomEnvironmentEdgeConductance W x).toReal := by
    rw [randomEnvironmentConductance_vertexWeight,
      ENNReal.toReal_add (randomEnvironmentEdgeConductance_ne_top hW (x - 1))
        (randomEnvironmentEdgeConductance_ne_top hW x)]
  have haverage :
      u x =
        ((randomEnvironmentEdgeConductance W (x - 1)).toReal /
            (conductance (randomEnvironmentConductance W) x).toReal) * u (x - 1) +
          ((randomEnvironmentEdgeConductance W x).toReal /
            (conductance (randomEnvironmentConductance W) x).toReal) * u (x + 1) := by
    calc
      u x = ∑' y : ℤ, f y := hu_tsum
      _ = f (x - 1) + f (x + 1) := hsplit
      _ =
          ((randomEnvironmentEdgeConductance W (x - 1)).toReal /
              (conductance (randomEnvironmentConductance W) x).toReal) * u (x - 1) +
            ((randomEnvironmentEdgeConductance W x).toReal /
              (conductance (randomEnvironmentConductance W) x).toReal) * u (x + 1) := by
            simp [f, hleftWeight, hrightWeight]
  have hweighted :
      (conductance (randomEnvironmentConductance W) x).toReal * u x =
        (randomEnvironmentEdgeConductance W (x - 1)).toReal * u (x - 1) +
          (randomEnvironmentEdgeConductance W x).toReal * u (x + 1) := by
    -- Proof comment: clear the common row denominator in the two-neighbor average.
    rw [haverage]
    field_simp [hrow_toReal_ne_zero]
  have hweighted' :
      ((randomEnvironmentEdgeConductance W (x - 1)).toReal +
          (randomEnvironmentEdgeConductance W x).toReal) * u x =
        (randomEnvironmentEdgeConductance W (x - 1)).toReal * u (x - 1) +
          (randomEnvironmentEdgeConductance W x).toReal * u (x + 1) := by
    simpa [hrow_toReal] using hweighted
  -- Proof comment: rearranging the weighted-average identity yields the conserved current across
  -- the two edges adjacent to `x`.
  linarith

/-- Prefix sums of successive drops telescope to the endpoint
difference. -/
private theorem randomEnvironment_prefixDrops_telescope (u : ℕ → ℝ) (k : ℕ) :
    Finset.sum (Finset.range k) (fun i ↦ (u (i + 1) - u i)) = u k - u 0 := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      -- Proof comment: split off the last edge drop and telescope the earlier prefix inductively.
      rw [Finset.sum_range_succ, ih]
      ring

/-- Once the RWRE profile is harmonic at every positive interior vertex
of a finite corridor, the conductance-weighted edge current is constant along that corridor. -/
private theorem harmonicCurrentConstOnNatSegment
    (hW : W.IsElliptic) {u : ℤ → ℝ} {N : ℕ}
    (hharm :
      ∀ i : ℕ, i < N →
        u ((i + 1 : ℕ) : ℤ) =
          ∫ y, u y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W))
            ((i + 1 : ℕ) : ℤ))) :
    ∀ i : ℕ, i ≤ N →
      (randomEnvironmentEdgeConductance W (i : ℤ)).toReal *
          (u ((i + 1 : ℕ) : ℤ) - u (i : ℤ)) =
        (randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0) := by
  intro i hi
  induction i with
  | zero =>
      -- Proof comment: the base current is already the reference current.
      simp
  | succ i ih =>
      have hi_lt : i < N := Nat.lt_of_succ_le hi
      have hstep :=
        randomEnvironment_harmonicCurrent_eq
          (W := W) hW (u := u) (x := ((i + 1 : ℕ) : ℤ)) (hharm i hi_lt)
      have hxPrev : (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) := by
        omega
      have hxNext : (((i + 1 : ℕ) : ℤ) + 1) = ((i + 2 : ℕ) : ℤ) := by
        omega
      calc
        (randomEnvironmentEdgeConductance W ((i + 1 : ℕ) : ℤ)).toReal *
            (u ((i + 2 : ℕ) : ℤ) - u ((i + 1 : ℕ) : ℤ))
            =
          (randomEnvironmentEdgeConductance W (i : ℤ)).toReal *
            (u ((i + 1 : ℕ) : ℤ) - u (i : ℤ)) := by
              simpa [hxPrev, hxNext] using! hstep.symm
        _ =
          (randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0) :=
            ih (Nat.le_of_lt hi_lt)

/-- On the reflected negative corridor, harmonicity again forces a
constant conductance-weighted current after reindexing by `ℕ`. -/
private theorem harmonicCurrentStep_negSucc
    (hW : W.IsElliptic) {u : ℤ → ℝ} {i : ℕ}
    (hu :
      u (-((i + 1 : ℕ) : ℤ)) =
        ∫ y, u y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W))
          (-((i + 1 : ℕ) : ℤ)))) :
    (randomEnvironmentEdgeConductance W (Int.negSucc (i + 1))).toReal *
        (u (-((i + 2 : ℕ) : ℤ)) - u (-((i + 1 : ℕ) : ℤ))) =
      (randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal *
        (u (-((i + 1 : ℕ) : ℤ)) - u (-((i : ℕ) : ℤ))) := by
  have hstep :=
    randomEnvironment_harmonicCurrent_eq
      (W := W) hW (u := u) (x := -((i + 1 : ℕ) : ℤ)) hu
  have hx : (-((i + 1 : ℕ) : ℤ) : ℤ) = Int.negSucc i := by
    omega
  have hxPrev : ((-((i + 1 : ℕ) : ℤ) : ℤ) - 1) = Int.negSucc (i + 1) := by
    omega
  have hxNext : ((-((i + 1 : ℕ) : ℤ) : ℤ) + 1) = -((i : ℕ) : ℤ) := by
    omega
  have hxPrevNorm : (-1 + -((i : ℕ) : ℤ) - 1 : ℤ) = Int.negSucc (i + 1) := by
    omega
  have hxNorm : (-1 + -((i : ℕ) : ℤ) : ℤ) = Int.negSucc i := by
    omega
  have hxNegTwo : (-2 + -((i : ℕ) : ℤ) : ℤ) = Int.negSucc (i + 1) := by
    omega
  have hxSuccNegSucc : (Int.negSucc i : ℤ) + 1 = -((i : ℕ) : ℤ) := by
    simp
  have hnormalized :
      (randomEnvironmentEdgeConductance W (Int.negSucc (i + 1))).toReal *
          (u (-((i + 1 : ℕ) : ℤ)) - u (-((i + 2 : ℕ) : ℤ))) =
        (randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal *
          (u (-((i : ℕ) : ℤ)) - u (-((i + 1 : ℕ) : ℤ))) := by
    -- Proof comment: rewrite the harmonic current identity into the stable `Int.negSucc`
    -- indexing before changing the drop orientation.
    simpa [hx, hxPrev, hxNext, hxPrevNorm, hxNorm, hxNegTwo, hxSuccNegSucc,
      randomEnvironmentEdgeConductance_negSucc]
      using hstep
  -- Proof comment: both sides change sign when the edge drops are written in corridor order.
  linarith

/-- On the reflected negative corridor, harmonicity again forces a
constant conductance-weighted current after reindexing by `ℕ`. -/
private theorem harmonicCurrentConstOnNegSuccSegment
    (hW : W.IsElliptic) {u : ℤ → ℝ} {N : ℕ}
    (hharm :
      ∀ i : ℕ, i < N →
        u (-((i + 1 : ℕ) : ℤ)) =
          ∫ y, u y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W))
            (-((i + 1 : ℕ) : ℤ)))) :
    ∀ i : ℕ, i ≤ N →
      (randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal *
          (u (-((i + 1 : ℕ) : ℤ)) - u (-((i : ℕ) : ℤ))) =
        (randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0) := by
  intro i hi
  induction i with
  | zero =>
      -- Proof comment: the first reflected edge is already the reference current.
      simp
  | succ i ih =>
      have hi_lt : i < N := Nat.lt_of_succ_le hi
      have hstep :=
        harmonicCurrentStep_negSucc
          (W := W) hW (u := u) (i := i) (hharm i hi_lt)
      calc
        (randomEnvironmentEdgeConductance W (Int.negSucc (i + 1))).toReal *
            (u (-((i + 2 : ℕ) : ℤ)) - u (-((i + 1 : ℕ) : ℤ)))
            =
          (randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal *
            (u (-((i + 1 : ℕ) : ℤ)) - u (-((i : ℕ) : ℤ))) := hstep
        _ =
          (randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0) :=
            ih (Nat.le_of_lt hi_lt)

/-- A constant finite-segment current integrates to the endpoint
difference times the reciprocal-weight sum. -/
private theorem boundaryDifference_eq_current_mul_prefixSum
    {c u : ℕ → ℝ} {N : ℕ} {J : ℝ}
    (hc : ∀ i : ℕ, i ≤ N → c i ≠ 0)
    (hcurrent : ∀ i : ℕ, i ≤ N → c i * (u (i + 1) - u i) = J) :
    u (N + 1) - u 0 =
      J * Finset.sum (Finset.range (N + 1)) (fun i ↦ (c i)⁻¹) := by
  calc
    u (N + 1) - u 0
        = Finset.sum (Finset.range (N + 1)) (fun i ↦ (u (i + 1) - u i)) := by
            symm
            exact randomEnvironment_prefixDrops_telescope u (N + 1)
    _ = Finset.sum (Finset.range (N + 1)) (fun i ↦ J * (c i)⁻¹) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hci : c i ≠ 0 := hc i hi_le
          apply mul_right_cancel₀ hci
          calc
            (u (i + 1) - u i) * c i = c i * (u (i + 1) - u i) := by ring
            _ = J := hcurrent i hi_le
            _ = (J * (c i)⁻¹) * c i := by
                  field_simp [hci]
    _ = J * Finset.sum (Finset.range (N + 1)) (fun i ↦ (c i)⁻¹) := by
          rw [Finset.mul_sum]

/-- The reciprocal real conductances on the positive ray are exactly
the real-valued right Solomon prefix terms. -/
private theorem rightEdgeConductanceInverseSum_eq_rightPrefixSum_toReal
    (hW : W.IsElliptic) (N : ℕ) :
    Finset.sum (Finset.range (N + 1))
        (fun i ↦ ((randomEnvironmentEdgeConductance W (i : ℤ)).toReal)⁻¹) =
      (randomEnvironmentRightPrefixSum W N).toReal := by
  -- Proof comment: on the nonnegative ray the bridge conductance is the inverse prefix product,
  -- so taking the reciprocal after `toReal` recovers the Solomon term itself.
  rw [randomEnvironmentRightPrefixSum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    have hi_nonneg : (0 : ℤ) ≤ (i : ℤ) := by
      exact_mod_cast Nat.zero_le i
    rw [randomEnvironmentEdgeConductance, ite_eq_left hi_nonneg]
    simpa using congrArg Inv.inv
      (ENNReal.toReal_inv (randomEnvironmentRightSeriesTerm W i))
  · intro i hi
    exact randomEnvironmentRightSeriesTerm_ne_top (W := W) hW i

/-- The reciprocal real conductances on the reflected negative ray are
exactly the real-valued left Solomon prefix terms. -/
private theorem leftEdgeConductanceInverseSum_eq_leftPrefixSum_toReal
    (hW : W.IsElliptic) (N : ℕ) :
    Finset.sum (Finset.range (N + 1))
        (fun i ↦ ((randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal)⁻¹) =
      (randomEnvironmentLeftPrefixSum W N).toReal := by
  -- Proof comment: the `Int.negSucc` normal form exposes the reflected left prefix owner
  -- directly, so the same reciprocal-to-term rewrite works on the negative ray.
  rw [randomEnvironmentLeftPrefixSum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    rw [randomEnvironmentEdgeConductance_negSucc]
    simpa using congrArg Inv.inv
      (ENNReal.toReal_inv (randomEnvironmentLeftSeriesTerm W i))
  · intro i hi
    exact randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW i

/-- On the positive branch with boundary `{0, N + 1}`, the boundary
current through the first edge is the reciprocal of the positive Solomon prefix-resistance sum. -/
private theorem rightBoundaryFA_mul_edge_eq_rightPrefixInv
    (hW : W.IsElliptic) (N : ℕ) :
    (randomEnvironmentEdgeConductance W 0).toReal *
        F_A P X ({0} : Set ℤ) 1 (((N + 1 : ℕ) : ℤ)) =
      (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let u : ℤ → ℝ := fun z ↦ F_A P X ({0} : Set ℤ) z right
  have hharm :
      ∀ i : ℕ, i < N →
        u ((i + 1 : ℕ) : ℤ) =
          ∫ y, u y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W))
            ((i + 1 : ℕ) : ℤ)) := by
    intro i hi
    apply F_A_average_eq_outside_insert_boundary
      (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
      (A := ({0} : Set ℤ)) (b := right)
    simp [right]
    omega
  have hcurrent :=
    harmonicCurrentConstOnNatSegment (W := W) hW (u := u) (N := N) hharm
  have hconductance_ne :
      ∀ i : ℕ, i ≤ N →
        (randomEnvironmentEdgeConductance W (i : ℤ)).toReal ≠ 0 := by
    intro i hi
    exact (ENNReal.toReal_pos
      (randomEnvironmentEdgeConductance_pos (W := W) hW (i : ℤ)).ne'
      (randomEnvironmentEdgeConductance_ne_top (W := W) hW (i : ℤ))).ne'
  have htelescoped :=
    boundaryDifference_eq_current_mul_prefixSum
      (c := fun i ↦ (randomEnvironmentEdgeConductance W (i : ℤ)).toReal)
      (u := fun i ↦ u (i : ℤ))
      (N := N)
      (J := (randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0))
      hconductance_ne
      (fun i hi ↦ by simpa using hcurrent i hi)
  have hzero :
      u 0 = 0 := by
    have hmem : (0 : ℤ) ∈ insert right ({0} : Set ℤ) := by simp
    have hneq : (0 : ℤ) ≠ right := by
      simp [right]
      omega
    simpa [u, hneq] using
      (F_A_eq_boundaryDatum_on_insert_boundary
        (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
        (A := ({0} : Set ℤ)) (b := right) (x := (0 : ℤ)) hmem)
  have hright :
      u right = 1 := by
    have hmem : right ∈ insert right ({0} : Set ℤ) := by simp
    simpa [u] using
      (F_A_eq_boundaryDatum_on_insert_boundary
        (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
        (A := ({0} : Set ℤ)) (b := right) (x := right) hmem)
  have hs_pos : 0 < (randomEnvironmentRightPrefixSum W N).toReal := by
    have hterm0 :
        0 < (randomEnvironmentRightSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentRightSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentRightSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentRightSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentRightSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentRightSeriesTerm_ne_top (W := W) hW i
  have hs_ne : (randomEnvironmentRightPrefixSum W N).toReal ≠ 0 := hs_pos.ne'
  have htelescoped' :
      u right - u 0 =
        ((randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal := by
    rw [rightEdgeConductanceInverseSum_eq_rightPrefixSum_toReal (W := W) hW N] at htelescoped
    simpa [right] using htelescoped
  have hprod :
      ((randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal = 1 := by
    have hmain : 1 =
        ((randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal := by
      simpa [hzero, hright] using htelescoped'
    exact hmain.symm
  have hcurrentValue :
      (randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0) =
        (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by
    apply mul_right_cancel₀ hs_ne
    calc
      ((randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal = 1 := hprod
      _ =
          (randomEnvironmentRightPrefixSum W N).toReal⁻¹ *
            (randomEnvironmentRightPrefixSum W N).toReal := by
            field_simp [hs_ne]
  have hdrop : u 1 - u 0 = u 1 := by
    rw [hzero, sub_zero]
  have hcurrentValue' :
      (randomEnvironmentEdgeConductance W 0).toReal * u 1 =
        (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by
    rw [← hdrop]
    exact hcurrentValue
  -- Proof comment: the right endpoint contributes the boundary value `1`, while the left
  -- endpoint contributes `0`, so the conserved current is exactly the reciprocal prefix sum.
  simpa [right, u] using hcurrentValue'

/-- On the negative branch with boundary `{-(N + 1), 0}`, the boundary
current through the first left edge is the reciprocal of the reflected Solomon prefix-resistance
sum. -/
private theorem leftBoundaryFA_mul_edge_eq_leftPrefixInv
    (hW : W.IsElliptic) (N : ℕ) :
    (randomEnvironmentEdgeConductance W (-1)).toReal *
        F_A P X ({0} : Set ℤ) (-1) (-((N + 1 : ℕ) : ℤ)) =
      (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let u : ℤ → ℝ := fun z ↦ F_A P X ({0} : Set ℤ) z left
  have hharm :
      ∀ i : ℕ, i < N →
        u (-((i + 1 : ℕ) : ℤ)) =
          ∫ y, u y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W))
            (-((i + 1 : ℕ) : ℤ))) := by
    intro i hi
    apply F_A_average_eq_outside_insert_boundary
      (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
      (A := ({0} : Set ℤ)) (b := left)
    simp [left]
    omega
  have hcurrent :=
    harmonicCurrentConstOnNegSuccSegment (W := W) hW (u := u) (N := N) hharm
  have hconductance_ne :
      ∀ i : ℕ, i ≤ N →
        (randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal ≠ 0 := by
    intro i hi
    exact (ENNReal.toReal_pos
      (randomEnvironmentEdgeConductance_pos (W := W) hW (Int.negSucc i)).ne'
      (randomEnvironmentEdgeConductance_ne_top (W := W) hW (Int.negSucc i))).ne'
  have htelescoped :=
    boundaryDifference_eq_current_mul_prefixSum
      (c := fun i ↦ (randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal)
      (u := fun i ↦ u (-((i : ℕ) : ℤ)))
      (N := N)
      (J := (randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0))
      hconductance_ne
      (fun i hi ↦ by simpa using hcurrent i hi)
  have hzero :
      u 0 = 0 := by
    have hmem : (0 : ℤ) ∈ insert left ({0} : Set ℤ) := by simp
    have hneq : (0 : ℤ) ≠ left := by
      simp [left]
      omega
    simpa [u, hneq] using
      (F_A_eq_boundaryDatum_on_insert_boundary
        (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
        (A := ({0} : Set ℤ)) (b := left) (x := (0 : ℤ)) hmem)
  have hleft :
      u left = 1 := by
    have hmem : left ∈ insert left ({0} : Set ℤ) := by simp
    simpa [u] using
      (F_A_eq_boundaryDatum_on_insert_boundary
        (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
        (A := ({0} : Set ℤ)) (b := left) (x := left) hmem)
  have hs_pos : 0 < (randomEnvironmentLeftPrefixSum W N).toReal := by
    have hterm0 :
        0 < (randomEnvironmentLeftSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentLeftSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentLeftSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentLeftSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW i
  have hs_ne : (randomEnvironmentLeftPrefixSum W N).toReal ≠ 0 := hs_pos.ne'
  have htelescoped' :
      u left - u 0 =
        ((randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal := by
    rw [leftEdgeConductanceInverseSum_eq_leftPrefixSum_toReal (W := W) hW N] at htelescoped
    simpa [left] using htelescoped
  have hprod :
      ((randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal = 1 := by
    have hmain : 1 =
        ((randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal := by
      simpa [hzero, hleft] using htelescoped'
    exact hmain.symm
  have hcurrentValue :
      (randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0) =
        (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ := by
    apply mul_right_cancel₀ hs_ne
    calc
      ((randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal = 1 := hprod
      _ =
          (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ *
            (randomEnvironmentLeftPrefixSum W N).toReal := by
            field_simp [hs_ne]
  have hdrop : u (-1) - u 0 = u (-1) := by
    rw [hzero, sub_zero]
  have hcurrentValue' :
      (randomEnvironmentEdgeConductance W (-1)).toReal * u (-1) =
        (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ := by
    rw [← hdrop]
    exact hcurrentValue
  -- Proof comment: the reflected corridor has the same telescoping shape, now with the boundary
  -- value `1` at the left endpoint.
  simpa [left, u] using hcurrentValue'

/-- On the right half of the symmetric corridor
`[-(N + 1), N + 1]`, the conductance-weighted drop across the first right edge is the value at
`0` divided by the right Solomon prefix-resistance sum. -/
private theorem twoRayCorridorRightFlux_eq_u0_mul_rightPrefixInv
    (hW : W.IsElliptic) (N : ℕ) :
    let left : ℤ := -((N + 1 : ℕ) : ℤ)
    let right : ℤ := ((N + 1 : ℕ) : ℤ)
    let u : ℤ → ℝ := fun z ↦ F_A P X ({right} : Set ℤ) z left
    (randomEnvironmentEdgeConductance W 0).toReal * (u 0 - u 1) =
      u 0 *
        (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let u : ℤ → ℝ := fun z ↦ F_A P X ({right} : Set ℤ) z left
  have hharm :
      ∀ i : ℕ, i < N →
        u ((i + 1 : ℕ) : ℤ) =
          ∫ y, u y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W))
            ((i + 1 : ℕ) : ℤ)) := by
    intro i hi
    apply F_A_average_eq_outside_insert_boundary
      (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
      (A := ({right} : Set ℤ)) (b := left)
    simp [left, right]
    omega
  have hcurrent :=
    harmonicCurrentConstOnNatSegment (W := W) hW (u := u) (N := N) hharm
  have hconductance_ne :
      ∀ i : ℕ, i ≤ N →
        (randomEnvironmentEdgeConductance W (i : ℤ)).toReal ≠ 0 := by
    intro i hi
    exact (ENNReal.toReal_pos
      (randomEnvironmentEdgeConductance_pos (W := W) hW (i : ℤ)).ne'
      (randomEnvironmentEdgeConductance_ne_top (W := W) hW (i : ℤ))).ne'
  have htelescoped :=
    boundaryDifference_eq_current_mul_prefixSum
      (c := fun i ↦ (randomEnvironmentEdgeConductance W (i : ℤ)).toReal)
      (u := fun i ↦ u (i : ℤ))
      (N := N)
      (J := (randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0))
      hconductance_ne
      (fun i hi ↦ by simpa using hcurrent i hi)
  have hright :
      u right = 0 := by
    have hmem : right ∈ insert left ({right} : Set ℤ) := by simp
    have hneq : right ≠ left := by
      simp [left, right]
      omega
    simpa [u, hneq] using
      (F_A_eq_boundaryDatum_on_insert_boundary
        (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
        (A := ({right} : Set ℤ)) (b := left) (x := right) hmem)
  have hs_pos : 0 < (randomEnvironmentRightPrefixSum W N).toReal := by
    have hterm0 :
        0 < (randomEnvironmentRightSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentRightSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentRightSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentRightSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentRightSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentRightSeriesTerm_ne_top (W := W) hW i
  have hs_ne : (randomEnvironmentRightPrefixSum W N).toReal ≠ 0 := hs_pos.ne'
  have htelescoped' :
      u right - u 0 =
        ((randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal := by
    rw [rightEdgeConductanceInverseSum_eq_rightPrefixSum_toReal (W := W) hW N] at htelescoped
    simpa [right] using htelescoped
  have hprod :
      ((randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal = -u 0 := by
    have hmain : -u 0 =
        ((randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal := by
      simpa [hright] using htelescoped'
    exact hmain.symm
  have hcurrentValue :
      (randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0) =
        -u 0 * (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by
    apply mul_right_cancel₀ hs_ne
    calc
      ((randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal = -u 0 := hprod
      _ =
          (-u 0 * (randomEnvironmentRightPrefixSum W N).toReal⁻¹) *
            (randomEnvironmentRightPrefixSum W N).toReal := by
            field_simp [hs_ne]
  -- Proof comment: the right boundary now carries the value `0`, so the telescoped difference
  -- is `-u 0`; flipping the edge orientation produces the flux formula used at the origin.
  calc
    (randomEnvironmentEdgeConductance W 0).toReal * (u 0 - u 1)
        = -((randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0)) := by ring
    _ = -(-u 0 * (randomEnvironmentRightPrefixSum W N).toReal⁻¹) := by rw [hcurrentValue]
    _ = u 0 * (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by ring

/-- On the left half of the symmetric corridor
`[-(N + 1), N + 1]`, the conductance-weighted drop across the first left edge is
`1 - u(0)` divided by the left Solomon prefix-resistance sum. -/
private theorem twoRayCorridorLeftFlux_eq_oneSubU0_mul_leftPrefixInv
    (hW : W.IsElliptic) (N : ℕ) :
    let left : ℤ := -((N + 1 : ℕ) : ℤ)
    let right : ℤ := ((N + 1 : ℕ) : ℤ)
    let u : ℤ → ℝ := fun z ↦ F_A P X ({right} : Set ℤ) z left
    (randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0) =
      (1 - u 0) *
        (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let u : ℤ → ℝ := fun z ↦ F_A P X ({right} : Set ℤ) z left
  have hharm :
      ∀ i : ℕ, i < N →
        u (-((i + 1 : ℕ) : ℤ)) =
          ∫ y, u y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W))
            (-((i + 1 : ℕ) : ℤ))) := by
    intro i hi
    apply F_A_average_eq_outside_insert_boundary
      (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
      (A := ({right} : Set ℤ)) (b := left)
    simp [left, right]
    omega
  have hcurrent :=
    harmonicCurrentConstOnNegSuccSegment (W := W) hW (u := u) (N := N) hharm
  have hconductance_ne :
      ∀ i : ℕ, i ≤ N →
        (randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal ≠ 0 := by
    intro i hi
    exact (ENNReal.toReal_pos
      (randomEnvironmentEdgeConductance_pos (W := W) hW (Int.negSucc i)).ne'
      (randomEnvironmentEdgeConductance_ne_top (W := W) hW (Int.negSucc i))).ne'
  have htelescoped :=
    boundaryDifference_eq_current_mul_prefixSum
      (c := fun i ↦ (randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal)
      (u := fun i ↦ u (-((i : ℕ) : ℤ)))
      (N := N)
      (J := (randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0))
      hconductance_ne
      (fun i hi ↦ by simpa using hcurrent i hi)
  have hleft :
      u left = 1 := by
    have hmem : left ∈ insert left ({right} : Set ℤ) := by simp
    simpa [u] using
      (F_A_eq_boundaryDatum_on_insert_boundary
        (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
        (A := ({right} : Set ℤ)) (b := left) (x := left) hmem)
  have hs_pos : 0 < (randomEnvironmentLeftPrefixSum W N).toReal := by
    have hterm0 :
        0 < (randomEnvironmentLeftSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentLeftSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentLeftSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentLeftSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW i
  have hs_ne : (randomEnvironmentLeftPrefixSum W N).toReal ≠ 0 := hs_pos.ne'
  have htelescoped' :
      u left - u 0 =
        ((randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal := by
    rw [leftEdgeConductanceInverseSum_eq_leftPrefixSum_toReal (W := W) hW N] at htelescoped
    simpa [left] using htelescoped
  have hprod :
      ((randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal = 1 - u 0 := by
    have hmain : 1 - u 0 =
        ((randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal := by
      simpa [hleft] using htelescoped'
    exact hmain.symm
  have hcurrentValue :
      (randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0) =
        (1 - u 0) * (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ := by
    apply mul_right_cancel₀ hs_ne
    calc
      ((randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal = 1 - u 0 := hprod
      _ =
          ((1 - u 0) * (randomEnvironmentLeftPrefixSum W N).toReal⁻¹) *
            (randomEnvironmentLeftPrefixSum W N).toReal := by
            field_simp [hs_ne]
  -- Proof comment: the left endpoint contributes the boundary value `1`, so the reflected
  -- telescoping identity directly gives the `1 - u 0` flux factor.
  simpa [left, right, u] using hcurrentValue

/-- The symmetric finite-corridor left-exit probability at `0` is the
right prefix resistance divided by the total left-plus-right prefix resistance. -/
private theorem twoRayLeftExitProbability_eq_prefixRatio
    (hW : W.IsElliptic) (N : ℕ) :
    let left : ℤ := -((N + 1 : ℕ) : ℤ)
    let right : ℤ := ((N + 1 : ℕ) : ℤ)
    F_A P X ({right} : Set ℤ) 0 left = randomEnvironmentLeftExitPrefixRatio W N := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let u : ℤ → ℝ := fun z ↦ F_A P X ({right} : Set ℤ) z left
  let leftSum : ℝ≥0∞ := randomEnvironmentLeftPrefixSum W N
  let rightSum : ℝ≥0∞ := randomEnvironmentRightPrefixSum W N
  have hx : (0 : ℤ) ∉ insert left ({right} : Set ℤ) := by
    simp [left, right]
    omega
  have hharm :
      u 0 = ∫ y, u y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W)) 0) :=
    F_A_average_eq_outside_insert_boundary
      (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
      (A := ({right} : Set ℤ)) (b := left) hx
  have hcurrent :
      (randomEnvironmentEdgeConductance W (-1)).toReal * (u 0 - u (-1)) =
        (randomEnvironmentEdgeConductance W 0).toReal * (u 1 - u 0) :=
    randomEnvironment_harmonicCurrent_eq
      (W := W) hW (u := u) (x := 0) hharm
  have hbalance :
      (randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0) =
        (randomEnvironmentEdgeConductance W 0).toReal * (u 0 - u 1) := by
    linarith
  have hleftFlux :
      (randomEnvironmentEdgeConductance W (-1)).toReal * (u (-1) - u 0) =
        (1 - u 0) * (leftSum.toReal)⁻¹ := by
    simpa [left, right, u, leftSum] using
      twoRayCorridorLeftFlux_eq_oneSubU0_mul_leftPrefixInv
        (W := W) (P := P) (X := X) hW N
  have hrightFlux :
      (randomEnvironmentEdgeConductance W 0).toReal * (u 0 - u 1) =
        u 0 * (rightSum.toReal)⁻¹ := by
    simpa [left, right, u, rightSum] using
      twoRayCorridorRightFlux_eq_u0_mul_rightPrefixInv
        (W := W) (P := P) (X := X) hW N
  have hleftSum_pos : 0 < leftSum.toReal := by
    have hterm0 :
        0 < (randomEnvironmentLeftSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentLeftSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentLeftSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentLeftSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW i
  have hrightSum_pos : 0 < rightSum.toReal := by
    have hterm0 :
        0 < (randomEnvironmentRightSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentRightSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentRightSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentRightSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentRightSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentRightSeriesTerm_ne_top (W := W) hW i
  have hleftSum_ne : leftSum.toReal ≠ 0 := hleftSum_pos.ne'
  have hrightSum_ne : rightSum.toReal ≠ 0 := hrightSum_pos.ne'
  have hsum_ne : leftSum.toReal + rightSum.toReal ≠ 0 := (add_pos hleftSum_pos hrightSum_pos).ne'
  have hratio :
      (1 - u 0) / leftSum.toReal = u 0 / rightSum.toReal := by
    calc
      (1 - u 0) / leftSum.toReal
          = (1 - u 0) * (leftSum.toReal)⁻¹ := by rw [div_eq_mul_inv]
      _ = u 0 * (rightSum.toReal)⁻¹ := by rw [← hleftFlux, hbalance, hrightFlux]
      _ = u 0 / rightSum.toReal := by rw [div_eq_mul_inv]
  have hcross :
      (1 - u 0) * rightSum.toReal = u 0 * leftSum.toReal := by
    have hratio' := hratio
    field_simp [hleftSum_ne, hrightSum_ne] at hratio'
    linarith
  have hfinal :
      u 0 = rightSum.toReal / (leftSum.toReal + rightSum.toReal) := by
    apply (eq_div_iff hsum_ne).2
    linarith
  -- Proof comment: the origin current balance turns the two half-corridor flux formulas into one
  -- scalar equation, whose solution is the finite Solomon prefix ratio.
  simpa [left, right, u, leftSum, rightSum, randomEnvironmentLeftExitPrefixRatio] using hfinal

/-- On the symmetric corridor `[-(N + 1), N + 1]`, the right-exit
probability is the complement of the left-exit probability. -/
private theorem twoRayCorridorRightFlux_eq_rightBoundaryGap_mul_rightPrefixInv
    (hW : W.IsElliptic) (N : ℕ) :
    let left : ℤ := -((N + 1 : ℕ) : ℤ)
    let right : ℤ := ((N + 1 : ℕ) : ℤ)
    let v : ℤ → ℝ := fun z ↦ F_A P X ({left} : Set ℤ) z right
    (randomEnvironmentEdgeConductance W 0).toReal * (v 1 - v 0) =
      (1 - v 0) * (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let v : ℤ → ℝ := fun z ↦ F_A P X ({left} : Set ℤ) z right
  have hharm :
      ∀ i : ℕ, i < N →
        v ((i + 1 : ℕ) : ℤ) =
          ∫ y, v y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W))
            ((i + 1 : ℕ) : ℤ)) := by
    intro i hi
    apply F_A_average_eq_outside_insert_boundary
      (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
      (A := ({left} : Set ℤ)) (b := right)
    simp [left, right]
    omega
  have hcurrent :=
    harmonicCurrentConstOnNatSegment (W := W) hW (u := v) (N := N) hharm
  have hconductance_ne :
      ∀ i : ℕ, i ≤ N →
        (randomEnvironmentEdgeConductance W (i : ℤ)).toReal ≠ 0 := by
    intro i hi
    exact (ENNReal.toReal_pos
      (randomEnvironmentEdgeConductance_pos (W := W) hW (i : ℤ)).ne'
      (randomEnvironmentEdgeConductance_ne_top (W := W) hW (i : ℤ))).ne'
  have htelescoped :=
    boundaryDifference_eq_current_mul_prefixSum
      (c := fun i ↦ (randomEnvironmentEdgeConductance W (i : ℤ)).toReal)
      (u := fun i ↦ v (i : ℤ))
      (N := N)
      (J := (randomEnvironmentEdgeConductance W 0).toReal * (v 1 - v 0))
      hconductance_ne
      (fun i hi ↦ by simpa using hcurrent i hi)
  have hright :
      v right = 1 := by
    have hmem : right ∈ insert right ({left} : Set ℤ) := by simp
    simpa [v] using
      (F_A_eq_boundaryDatum_on_insert_boundary
        (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
        (A := ({left} : Set ℤ)) (b := right) (x := right) hmem)
  have hs_pos : 0 < (randomEnvironmentRightPrefixSum W N).toReal := by
    have hterm0 :
        0 < (randomEnvironmentRightSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentRightSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentRightSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentRightSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentRightSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentRightSeriesTerm_ne_top (W := W) hW i
  have hs_ne : (randomEnvironmentRightPrefixSum W N).toReal ≠ 0 := hs_pos.ne'
  have htelescoped' :
      v right - v 0 =
        ((randomEnvironmentEdgeConductance W 0).toReal * (v 1 - v 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal := by
    rw [rightEdgeConductanceInverseSum_eq_rightPrefixSum_toReal (W := W) hW N] at htelescoped
    simpa [right] using htelescoped
  have hprod :
      ((randomEnvironmentEdgeConductance W 0).toReal * (v 1 - v 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal = 1 - v 0 := by
    have hmain : 1 - v 0 =
        ((randomEnvironmentEdgeConductance W 0).toReal * (v 1 - v 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal := by
      simpa [hright] using htelescoped'
    exact hmain.symm
  have hcurrentValue :
      (randomEnvironmentEdgeConductance W 0).toReal * (v 1 - v 0) =
        (1 - v 0) * (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by
    apply mul_right_cancel₀ hs_ne
    calc
      ((randomEnvironmentEdgeConductance W 0).toReal * (v 1 - v 0)) *
          (randomEnvironmentRightPrefixSum W N).toReal = 1 - v 0 := hprod
      _ =
          ((1 - v 0) * (randomEnvironmentRightPrefixSum W N).toReal⁻¹) *
            (randomEnvironmentRightPrefixSum W N).toReal := by
            field_simp [hs_ne]
  -- Proof comment: the right endpoint carries boundary value `1`, so the telescoped corridor
  -- current records the right-boundary gap `1 - v(0)`.
  simpa [left, right, v] using hcurrentValue

/-- On the left half of the symmetric corridor for the right-exit
profile, the conductance-weighted drop across the first left edge is `v(0)` divided by the left
Solomon prefix-resistance sum. -/
private theorem twoRayCorridorLeftFlux_eq_leftBoundaryGap_mul_leftPrefixInv
    (hW : W.IsElliptic) (N : ℕ) :
    let left : ℤ := -((N + 1 : ℕ) : ℤ)
    let right : ℤ := ((N + 1 : ℕ) : ℤ)
    let v : ℤ → ℝ := fun z ↦ F_A P X ({left} : Set ℤ) z right
    (randomEnvironmentEdgeConductance W (-1)).toReal * (v 0 - v (-1)) =
      v 0 * (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let v : ℤ → ℝ := fun z ↦ F_A P X ({left} : Set ℤ) z right
  have hharm :
      ∀ i : ℕ, i < N →
        v (-((i + 1 : ℕ) : ℤ)) =
          ∫ y, v y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W))
            (-((i + 1 : ℕ) : ℤ))) := by
    intro i hi
    apply F_A_average_eq_outside_insert_boundary
      (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
      (A := ({left} : Set ℤ)) (b := right)
    simp [left, right]
    omega
  have hcurrent :=
    harmonicCurrentConstOnNegSuccSegment (W := W) hW (u := v) (N := N) hharm
  have hconductance_ne :
      ∀ i : ℕ, i ≤ N →
        (randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal ≠ 0 := by
    intro i hi
    exact (ENNReal.toReal_pos
      (randomEnvironmentEdgeConductance_pos (W := W) hW (Int.negSucc i)).ne'
      (randomEnvironmentEdgeConductance_ne_top (W := W) hW (Int.negSucc i))).ne'
  have htelescoped :=
    boundaryDifference_eq_current_mul_prefixSum
      (c := fun i ↦ (randomEnvironmentEdgeConductance W (Int.negSucc i)).toReal)
      (u := fun i ↦ v (-((i : ℕ) : ℤ)))
      (N := N)
      (J := (randomEnvironmentEdgeConductance W (-1)).toReal * (v (-1) - v 0))
      hconductance_ne
      (fun i hi ↦ by simpa using hcurrent i hi)
  have hleft :
      v left = 0 := by
    have hmem : left ∈ insert right ({left} : Set ℤ) := by simp
    have hneq : left ≠ right := by
      simp [left, right]
      omega
    simpa [v, hneq] using
      (F_A_eq_boundaryDatum_on_insert_boundary
        (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
        (A := ({left} : Set ℤ)) (b := right) (x := left) hmem)
  have hs_pos : 0 < (randomEnvironmentLeftPrefixSum W N).toReal := by
    have hterm0 :
        0 < (randomEnvironmentLeftSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentLeftSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentLeftSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentLeftSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW i
  have hs_ne : (randomEnvironmentLeftPrefixSum W N).toReal ≠ 0 := hs_pos.ne'
  have htelescoped' :
      v left - v 0 =
        ((randomEnvironmentEdgeConductance W (-1)).toReal * (v (-1) - v 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal := by
    rw [leftEdgeConductanceInverseSum_eq_leftPrefixSum_toReal (W := W) hW N] at htelescoped
    simpa [left] using htelescoped
  have hprod :
      ((randomEnvironmentEdgeConductance W (-1)).toReal * (v (-1) - v 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal = -v 0 := by
    have hmain : -v 0 =
        ((randomEnvironmentEdgeConductance W (-1)).toReal * (v (-1) - v 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal := by
      simpa [hleft] using htelescoped'
    exact hmain.symm
  have hcurrentValue :
      (randomEnvironmentEdgeConductance W (-1)).toReal * (v (-1) - v 0) =
        -v 0 * (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ := by
    apply mul_right_cancel₀ hs_ne
    calc
      ((randomEnvironmentEdgeConductance W (-1)).toReal * (v (-1) - v 0)) *
          (randomEnvironmentLeftPrefixSum W N).toReal = -v 0 := hprod
      _ =
          (-v 0 * (randomEnvironmentLeftPrefixSum W N).toReal⁻¹) *
            (randomEnvironmentLeftPrefixSum W N).toReal := by
            field_simp [hs_ne]
  -- Proof comment: the left endpoint now carries boundary value `0`, so flipping the edge
  -- orientation converts the telescoped identity into the left-boundary gap formula.
  calc
    (randomEnvironmentEdgeConductance W (-1)).toReal * (v 0 - v (-1))
        = -((randomEnvironmentEdgeConductance W (-1)).toReal * (v (-1) - v 0)) := by ring
    _ = -(-v 0 * (randomEnvironmentLeftPrefixSum W N).toReal⁻¹) := by rw [hcurrentValue]
    _ = v 0 * (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ := by ring

/-- The symmetric finite-corridor right-exit probability at `0` is the
left prefix resistance divided by the total left-plus-right prefix resistance, proved directly
from the conserved-current identities. -/
private theorem twoRayRightExitProbability_eq_prefixRatioByCurrents
    (hW : W.IsElliptic) (N : ℕ) :
    let left : ℤ := -((N + 1 : ℕ) : ℤ)
    let right : ℤ := ((N + 1 : ℕ) : ℤ)
    F_A P X ({left} : Set ℤ) 0 right = randomEnvironmentRightExitPrefixRatio W N := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let v : ℤ → ℝ := fun z ↦ F_A P X ({left} : Set ℤ) z right
  let leftSum : ℝ≥0∞ := randomEnvironmentLeftPrefixSum W N
  let rightSum : ℝ≥0∞ := randomEnvironmentRightPrefixSum W N
  have hx : (0 : ℤ) ∉ insert right ({left} : Set ℤ) := by
    simp [left, right]
    omega
  have hharm :
      v 0 = ∫ y, v y ∂((discreteMatrixKernel (randomEnvironmentTransitionMatrix W)) 0) :=
    F_A_average_eq_outside_insert_boundary
      (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
      (A := ({left} : Set ℤ)) (b := right) hx
  have hcurrent :
      (randomEnvironmentEdgeConductance W (-1)).toReal * (v 0 - v (-1)) =
        (randomEnvironmentEdgeConductance W 0).toReal * (v 1 - v 0) :=
    randomEnvironment_harmonicCurrent_eq
      (W := W) hW (u := v) (x := 0) hharm
  have hleftFlux :
      (randomEnvironmentEdgeConductance W (-1)).toReal * (v 0 - v (-1)) =
        v 0 * (leftSum.toReal)⁻¹ := by
    simpa [left, right, v, leftSum] using
      twoRayCorridorLeftFlux_eq_leftBoundaryGap_mul_leftPrefixInv
        (W := W) (P := P) (X := X) hW N
  have hrightFlux :
      (randomEnvironmentEdgeConductance W 0).toReal * (v 1 - v 0) =
        (1 - v 0) * (rightSum.toReal)⁻¹ := by
    simpa [left, right, v, rightSum] using
      twoRayCorridorRightFlux_eq_rightBoundaryGap_mul_rightPrefixInv
        (W := W) (P := P) (X := X) hW N
  have hleftSum_pos : 0 < leftSum.toReal := by
    have hterm0 :
        0 < (randomEnvironmentLeftSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentLeftSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentLeftSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentLeftSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW i
  have hrightSum_pos : 0 < rightSum.toReal := by
    have hterm0 :
        0 < (randomEnvironmentRightSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentRightSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentRightSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentRightSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentRightSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentRightSeriesTerm_ne_top (W := W) hW i
  have hleftSum_ne : leftSum.toReal ≠ 0 := hleftSum_pos.ne'
  have hrightSum_ne : rightSum.toReal ≠ 0 := hrightSum_pos.ne'
  have hsum_ne : leftSum.toReal + rightSum.toReal ≠ 0 := (add_pos hleftSum_pos hrightSum_pos).ne'
  have hratio :
      v 0 / leftSum.toReal = (1 - v 0) / rightSum.toReal := by
    calc
      v 0 / leftSum.toReal = v 0 * (leftSum.toReal)⁻¹ := by rw [div_eq_mul_inv]
      _ = (1 - v 0) * (rightSum.toReal)⁻¹ := by rw [← hleftFlux, hcurrent, hrightFlux]
      _ = (1 - v 0) / rightSum.toReal := by rw [div_eq_mul_inv]
  have hcross :
      v 0 * rightSum.toReal = (1 - v 0) * leftSum.toReal := by
    have hratio' := hratio
    field_simp [hleftSum_ne, hrightSum_ne] at hratio'
    linarith
  have hfinal :
      v 0 = leftSum.toReal / (leftSum.toReal + rightSum.toReal) := by
    apply (eq_div_iff hsum_ne).2
    linarith
  -- Proof comment: the origin current balance now identifies the right-exit value with the left
  -- prefix resistance divided by the total corridor resistance.
  simpa [left, right, v, leftSum, rightSum, randomEnvironmentRightExitPrefixRatio] using hfinal

/-- The symmetric finite-corridor right-exit probability at `0` is the
left prefix resistance divided by the total left-plus-right prefix resistance. -/
private theorem twoRayRightExitProbability_eq_prefixRatio
    (hW : W.IsElliptic) (N : ℕ) :
    let left : ℤ := -((N + 1 : ℕ) : ℤ)
    let right : ℤ := ((N + 1 : ℕ) : ℤ)
    F_A P X ({left} : Set ℤ) 0 right = randomEnvironmentRightExitPrefixRatio W N := by
  simpa using
    twoRayRightExitProbability_eq_prefixRatioByCurrents
      (W := W) (P := P) (X := X) hW N

/-- A nearest-neighbor path started at `1` cannot first hit a negative
wall before it first hits `0`. -/
private theorem integerPath_not_mem_firstHitPathEvent_left_of_startOne
    (Y : ℕ → ℤ) (left : ℤ) (hleft : left < 0) (hstart : Y 0 = 1)
    (hstep : ∀ n : ℕ, Y (n + 1) = Y n + 1 ∨ Y (n + 1) = Y n - 1) :
    (fun n : ℕ ↦ Y n) ∉ firstHitPathEvent ({0} : Set ℤ) left := by
  intro hmem
  rcases hmem with ⟨n, hnleft, havoid⟩
  have hn_eq_left : Y n = left := by simpa using hnleft
  let S : Set ℕ := {m : ℕ | m ≤ n ∧ Y m ≤ 0}
  have hS_nonempty : S.Nonempty := ⟨n, le_rfl, by omega⟩
  let m : ℕ := Nat.find hS_nonempty
  have hm_spec : m ≤ n ∧ Y m ≤ 0 := Nat.find_spec hS_nonempty
  have hm_le_n : m ≤ n := hm_spec.1
  have hm_nonpos : Y m ≤ 0 := hm_spec.2
  have hm_pos : 0 < m := by
    by_contra hm_not_pos
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm_not_pos
    have : Y m = 1 := by simpa [m, hm_zero] using hstart
    omega
  have hm_pred_lt : m - 1 < m := Nat.pred_lt (Nat.ne_of_gt hm_pos)
  have hm_pred_not_nonpos : ¬ Y (m - 1) ≤ 0 := by
    intro hm_pred_nonpos
    have hm_pred_mem : m - 1 ∈ S := by
      exact ⟨le_trans (Nat.sub_le _ _) hm_le_n, hm_pred_nonpos⟩
    have hmin : m ≤ m - 1 := Nat.find_min' hS_nonempty hm_pred_mem
    exact Nat.not_lt_of_ge hmin hm_pred_lt
  have hm_pred_pos : 0 < Y (m - 1) := by
    omega
  have hm_succ : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hm_pos)
  rcases hstep (m - 1) with hm_right | hm_left
  · rw [hm_succ] at hm_right
    omega
  · rw [hm_succ] at hm_left
    by_cases hmn : m = n
    · have hm_eq_left : Y m = left := by simpa [hmn] using hn_eq_left
      omega
    · have hm_lt_n : m < n := lt_of_le_of_ne hm_le_n hmn
      have hm_not_mem : Y m ∉ ({left, 0} : Set ℤ) := by
        simpa [or_comm, or_left_comm] using havoid m hm_lt_n
      have hm_ne_zero : Y m ≠ 0 := by
        intro hm_zero
        exact hm_not_mem <| by simp [hm_zero]
      omega

/-- A nearest-neighbor path started at `-1` cannot first hit a positive
wall before it first hits `0`. -/
private theorem integerPath_not_mem_firstHitPathEvent_right_of_startNegOne
    (Y : ℕ → ℤ) (right : ℤ) (hright : 0 < right) (hstart : Y 0 = -1)
    (hstep : ∀ n : ℕ, Y (n + 1) = Y n + 1 ∨ Y (n + 1) = Y n - 1) :
    (fun n : ℕ ↦ Y n) ∉ firstHitPathEvent ({0} : Set ℤ) right := by
  intro hmem
  rcases hmem with ⟨n, hnright, havoid⟩
  have hn_eq_right : Y n = right := by simpa using hnright
  let S : Set ℕ := {m : ℕ | m ≤ n ∧ 0 ≤ Y m}
  have hS_nonempty : S.Nonempty := ⟨n, le_rfl, by omega⟩
  let m : ℕ := Nat.find hS_nonempty
  have hm_spec : m ≤ n ∧ 0 ≤ Y m := Nat.find_spec hS_nonempty
  have hm_le_n : m ≤ n := hm_spec.1
  have hm_nonneg : 0 ≤ Y m := hm_spec.2
  have hm_pos : 0 < m := by
    by_contra hm_not_pos
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm_not_pos
    have : Y m = -1 := by simpa [m, hm_zero] using hstart
    omega
  have hm_pred_lt : m - 1 < m := Nat.pred_lt (Nat.ne_of_gt hm_pos)
  have hm_pred_not_nonneg : ¬ 0 ≤ Y (m - 1) := by
    intro hm_pred_nonneg
    have hm_pred_mem : m - 1 ∈ S := by
      exact ⟨le_trans (Nat.sub_le _ _) hm_le_n, hm_pred_nonneg⟩
    have hmin : m ≤ m - 1 := Nat.find_min' hS_nonempty hm_pred_mem
    exact Nat.not_lt_of_ge hmin hm_pred_lt
  have hm_pred_neg : Y (m - 1) < 0 := by
    omega
  have hm_succ : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hm_pos)
  rcases hstep (m - 1) with hm_right | hm_left
  · rw [hm_succ] at hm_right
    by_cases hmn : m = n
    · have hm_eq_right : Y m = right := by simpa [hmn] using hn_eq_right
      omega
    · have hm_lt_n : m < n := lt_of_le_of_ne hm_le_n hmn
      have hm_not_mem : Y m ∉ ({right, 0} : Set ℤ) := by
        simpa [or_comm, or_left_comm] using havoid m hm_lt_n
      have hm_ne_zero : Y m ≠ 0 := by
        intro hm_zero
        exact hm_not_mem <| by simp [hm_zero]
      omega
  · rw [hm_succ] at hm_left
    omega

/-- Escaping from `0` to the two-ray boundary before returning to `0`
is exactly the shifted future-path event of first hitting one of the two corridor walls. -/
private theorem integerPath_escapeToTwoRayBoundary_iff_shiftedFutureWallHitUnion
    (Y : ℕ → ℤ) (N : ℕ) (hstart : Y 0 = 0)
    (hstep : ∀ n : ℕ, Y (n + 1) = Y n + 1 ∨ Y (n + 1) = Y n - 1) :
    (∃ n : ℕ, 0 < n ∧ Y n ∈ randomEnvironmentTwoRayBoundary N ∧
      ∀ m : ℕ, 0 < m → m ≤ n → Y m ≠ 0) ↔
      (fun n : ℕ ↦ Y (n + 1)) ∈ firstHitPathEvent ({0} : Set ℤ) (((N + 1 : ℕ) : ℤ)) ∪
        firstHitPathEvent ({0} : Set ℤ) (-((N + 1 : ℕ) : ℤ)) := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  constructor
  · rintro ⟨n, hn_pos, hn_boundary, hnozero⟩
    have hcases : Y n ≤ left ∨ right ≤ Y n := by
      simpa [randomEnvironmentTwoRayBoundary, left, right] using hn_boundary
    rcases hcases with hleft_hit | hright_hit
    · let S : Set ℕ := {k : ℕ | 0 < k ∧ Y k ≤ left}
      have hS_nonempty : S.Nonempty := ⟨n, hn_pos, hleft_hit⟩
      let k : ℕ := Nat.find hS_nonempty
      have hk_spec : 0 < k ∧ Y k ≤ left := Nat.find_spec hS_nonempty
      have hk_pos : 0 < k := hk_spec.1
      have hk_le_left : Y k ≤ left := hk_spec.2
      have hk_le_n : k ≤ n := Nat.find_min' hS_nonempty ⟨hn_pos, hleft_hit⟩
      have hk_pred_gt : left < Y (k - 1) := by
        by_cases hk_one : k = 1
        · rw [hk_one, hstart]
          omega
        · have hk_pred_pos : 0 < k - 1 := by omega
          have hk_pred_not_le : ¬ Y (k - 1) ≤ left := by
            intro hk_pred_le
            have hmin : k ≤ k - 1 := Nat.find_min' hS_nonempty ⟨hk_pred_pos, hk_pred_le⟩
            omega
          exact lt_of_not_ge hk_pred_not_le
      have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt hk_pos)
      have hk_eq_left : Y k = left := by
        rcases hstep (k - 1) with hk_right | hk_left
        · rw [hk_succ] at hk_right
          omega
        · rw [hk_succ] at hk_left
          omega
      right
      refine ⟨k - 1, ?_, ?_⟩
      · simpa [hk_succ, left] using hk_eq_left
      · intro m hm
        have hm_pos : 0 < m + 1 := Nat.succ_pos _
        have hm_lt_k : m + 1 < k := by omega
        have hm_ne_zero : Y (m + 1) ≠ 0 := hnozero (m + 1) hm_pos (le_trans hm_lt_k.le hk_le_n)
        have hm_gt_left : left < Y (m + 1) := by
          by_contra hm_not_gt
          have hm_le_left : Y (m + 1) ≤ left := le_of_not_gt hm_not_gt
          have hmin : k ≤ m + 1 := Nat.find_min' hS_nonempty ⟨hm_pos, hm_le_left⟩
          exact Nat.not_lt_of_ge hmin hm_lt_k
        have hm_not_mem : Y (m + 1) ∉ ({left, 0} : Set ℤ) := by
          simp [hm_gt_left.ne', hm_ne_zero]
        simpa [left, or_comm, or_left_comm] using hm_not_mem
    · let S : Set ℕ := {k : ℕ | 0 < k ∧ right ≤ Y k}
      have hS_nonempty : S.Nonempty := ⟨n, hn_pos, hright_hit⟩
      let k : ℕ := Nat.find hS_nonempty
      have hk_spec : 0 < k ∧ right ≤ Y k := Nat.find_spec hS_nonempty
      have hk_pos : 0 < k := hk_spec.1
      have hk_right_le : right ≤ Y k := hk_spec.2
      have hk_le_n : k ≤ n := Nat.find_min' hS_nonempty ⟨hn_pos, hright_hit⟩
      have hk_pred_lt : Y (k - 1) < right := by
        by_cases hk_one : k = 1
        · rw [hk_one, hstart]
          omega
        · have hk_pred_pos : 0 < k - 1 := by omega
          have hk_pred_not_ge : ¬ right ≤ Y (k - 1) := by
            intro hk_pred_ge
            have hmin : k ≤ k - 1 := Nat.find_min' hS_nonempty ⟨hk_pred_pos, hk_pred_ge⟩
            omega
          exact lt_of_not_ge hk_pred_not_ge
      have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt hk_pos)
      have hk_eq_right : Y k = right := by
        rcases hstep (k - 1) with hk_right | hk_left
        · rw [hk_succ] at hk_right
          omega
        · rw [hk_succ] at hk_left
          omega
      left
      refine ⟨k - 1, ?_, ?_⟩
      · simpa [hk_succ, right] using hk_eq_right
      · intro m hm
        have hm_pos : 0 < m + 1 := Nat.succ_pos _
        have hm_lt_k : m + 1 < k := by omega
        have hm_ne_zero : Y (m + 1) ≠ 0 := hnozero (m + 1) hm_pos (le_trans hm_lt_k.le hk_le_n)
        have hm_lt_right : Y (m + 1) < right := by
          by_contra hm_not_lt
          have hm_ge_right : right ≤ Y (m + 1) := le_of_not_gt hm_not_lt
          have hmin : k ≤ m + 1 := Nat.find_min' hS_nonempty ⟨hm_pos, hm_ge_right⟩
          exact Nat.not_lt_of_ge hmin hm_lt_k
        have hm_not_mem : Y (m + 1) ∉ ({right, 0} : Set ℤ) := by
          simp [hm_lt_right.ne, hm_ne_zero]
        simpa [right, or_comm, or_left_comm] using hm_not_mem
  · intro hhit
    rcases hhit with hright_hit | hleft_hit
    · rcases hright_hit with ⟨k, hk_right, hk_avoid⟩
      refine ⟨k + 1, Nat.succ_pos _, ?_, ?_⟩
      · have hk_mem : Y (k + 1) ∈ randomEnvironmentTwoRayBoundary N := by
          change Y (k + 1) ∈ Set.Iic left ∪ Set.Ici right
          right
          have hk_eq_right : Y (k + 1) = right := by
            simpa [right] using hk_right
          have hk_gt_cutoff : (N : ℤ) < Y (k + 1) := by
            rw [hk_eq_right]
            omega
          simpa [right] using hk_gt_cutoff
        exact hk_mem
      · intro m hm_pos hm_le
        by_cases hm_eq : m = k + 1
        · subst hm_eq
          have hright_ne_zero : right ≠ 0 := by omega
          intro hm_zero
          exact hright_ne_zero (hk_right.symm.trans hm_zero)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
          have hj_lt : j < k := by omega
          have hj_not_mem : Y (j + 1) ∉ ({right, 0} : Set ℤ) := by
            simpa [right, or_comm, or_left_comm] using hk_avoid j hj_lt
          intro hm_zero
          exact hj_not_mem <| by simp [hm_zero]
    · rcases hleft_hit with ⟨k, hk_left, hk_avoid⟩
      refine ⟨k + 1, Nat.succ_pos _, ?_, ?_⟩
      · have hk_mem : Y (k + 1) ∈ randomEnvironmentTwoRayBoundary N := by
          change Y (k + 1) ∈ Set.Iic left ∪ Set.Ici right
          left
          simpa [left] using hk_left.le
        exact hk_mem
      · intro m hm_pos hm_le
        by_cases hm_eq : m = k + 1
        · subst hm_eq
          have hleft_ne_zero : left ≠ 0 := by omega
          intro hm_zero
          exact hleft_ne_zero (hk_left.symm.trans hm_zero)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
          have hj_lt : j < k := by omega
          have hj_not_mem : Y (j + 1) ∉ ({left, 0} : Set ℤ) := by
            simpa [left, or_comm, or_left_comm] using hk_avoid j hj_lt
          intro hm_zero
          exact hj_not_mem <| by simp [hm_zero]

/-- Under the path law started from `1`, the left-wall first-hit path
event has zero mass because the walk must cross `0` before reaching the negative wall. -/
private theorem realizationPathKernel_leftWall_real_eq_zero_from_startOne
    (W : RandomEnvironment) [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (N : ℕ) :
    (realizationPathKernel (P := P) (X := X) (1 : ℤ)).real
        (firstHitPathEvent ({0} : Set ℤ) (-((N + 1 : ℕ) : ℤ))) = 0 := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let μ : Measure Ω := (P 1 : Measure Ω)
  let path : Ω → ℕ → ℤ := fun ω n ↦ X n ω
  have hpath_meas : Measurable path := by
    refine measurable_pi_iff.2 fun n ↦ ?_
    let hReal :
        IsMarkovProcessRealization
          (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X :=
      inferInstance
    exact hReal.measurable_process n
  have hbad_ae : ∀ᵐ ω ∂μ, ω ∈ (path ⁻¹'
      firstHitPathEvent ({0} : Set ℤ) left)ᶜ := by
    filter_upwards [initialState_ae_eq_start_local
      (p := randomEnvironmentTransitionMatrix W) (P := P) (X := X) (1 : ℤ),
      randomEnvironmentWalk_ae_nearestNeighbor (W := W) (P := P) (X := X) (1 : ℤ)] with
      ω hstart hstep
    simp [path]
    exact integerPath_not_mem_firstHitPathEvent_left_of_startOne
      (Y := fun n ↦ X n ω) left (by omega) hstart hstep
  have hpreimage_zero :
      μ (path ⁻¹' firstHitPathEvent ({0} : Set ℤ) left) = 0 := by
    simpa [ae_iff] using! hbad_ae
  calc
    (realizationPathKernel (P := P) (X := X) (1 : ℤ)).real
        (firstHitPathEvent ({0} : Set ℤ) left)
        = (μ (path ⁻¹' firstHitPathEvent ({0} : Set ℤ) left)).toReal := by
            change (((μ.map path) (firstHitPathEvent ({0} : Set ℤ) left)).toReal) = _
            rw [Measure.map_apply hpath_meas
              (firstHitPathEvent_measurable ({0} : Set ℤ) left)]
    _ = 0 := by rw [hpreimage_zero]; simp

/-- Under the path law started from `-1`, the right-wall first-hit
path event has zero mass because the walk must cross `0` before reaching the positive wall. -/
private theorem realizationPathKernel_rightWall_real_eq_zero_from_startNegOne
    (W : RandomEnvironment) [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (N : ℕ) :
    (realizationPathKernel (P := P) (X := X) (-1 : ℤ)).real
        (firstHitPathEvent ({0} : Set ℤ) (((N + 1 : ℕ) : ℤ))) = 0 := by
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let μ : Measure Ω := (P (-1) : Measure Ω)
  let path : Ω → ℕ → ℤ := fun ω n ↦ X n ω
  have hpath_meas : Measurable path := by
    refine measurable_pi_iff.2 fun n ↦ ?_
    let hReal :
        IsMarkovProcessRealization
          (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X :=
      inferInstance
    exact hReal.measurable_process n
  have hbad_ae : ∀ᵐ ω ∂μ, ω ∈ (path ⁻¹'
      firstHitPathEvent ({0} : Set ℤ) right)ᶜ := by
    filter_upwards [initialState_ae_eq_start_local
      (p := randomEnvironmentTransitionMatrix W) (P := P) (X := X) (-1 : ℤ),
      randomEnvironmentWalk_ae_nearestNeighbor (W := W) (P := P) (X := X) (-1 : ℤ)] with
      ω hstart hstep
    simp [path]
    exact integerPath_not_mem_firstHitPathEvent_right_of_startNegOne
      (Y := fun n ↦ X n ω) right (by omega) hstart hstep
  have hpreimage_zero :
      μ (path ⁻¹' firstHitPathEvent ({0} : Set ℤ) right) = 0 := by
    simpa [ae_iff] using! hbad_ae
  calc
    (realizationPathKernel (P := P) (X := X) (-1 : ℤ)).real
        (firstHitPathEvent ({0} : Set ℤ) right)
        = (μ (path ⁻¹' firstHitPathEvent ({0} : Set ℤ) right)).toReal := by
            change (((μ.map path) (firstHitPathEvent ({0} : Set ℤ) right)).toReal) = _
            rw [Measure.map_apply hpath_meas
              (firstHitPathEvent_measurable ({0} : Set ℤ) right)]
    _ = 0 := by rw [hpreimage_zero]; simp

/-- Multiplying the finite two-ray escape probability by the row
conductance at `0` gives the sum of the reciprocal left and right Solomon prefix resistances. -/
private theorem twoRayBoundaryConductance_mul_escape_eq_prefixInvSum
    (hW : W.IsElliptic) (N : ℕ) :
    conductance (randomEnvironmentConductance W) 0 *
        escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N) =
      (randomEnvironmentLeftPrefixSum W N)⁻¹ + (randomEnvironmentRightPrefixSum W N)⁻¹ := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let Bright : Set (ℕ → ℤ) := firstHitPathEvent ({0} : Set ℤ) right
  let Bleft : Set (ℕ → ℤ) := firstHitPathEvent ({0} : Set ℤ) left
  let Bwall : Set (ℕ → ℤ) := Bright ∪ Bleft
  let rowMass : ℤ → ℝ := fun z ↦
    (realizationPathKernel (P := P) (X := X) z).real Bwall
  let p : ℤ → ℤ → ℝ≥0∞ := randomEnvironmentTransitionMatrix W
  have hwall_meas : MeasurableSet Bwall := by
    exact (firstHitPathEvent_measurable ({0} : Set ℤ) right).union
      (firstHitPathEvent_measurable ({0} : Set ℤ) left)
  have hescape_ae :
      {ω | ∃ n : ℕ, 0 < n ∧ X n ω ∈ randomEnvironmentTwoRayBoundary N ∧
          ∀ m : ℕ, 0 < m → m ≤ n → X m ω ≠ 0} =ᵐ[(P 0 : Measure Ω)]
        ((futurePath X 1) ⁻¹' Bwall) := by
    filter_upwards [initialState_ae_eq_start_local
      (p := randomEnvironmentTransitionMatrix W) (P := P) (X := X) (0 : ℤ),
      randomEnvironmentWalk_ae_nearestNeighbor (W := W) (P := P) (X := X) (0 : ℤ)] with
      ω hstart hstep
    exact propext <| by
      change
        (∃ n : ℕ, 0 < n ∧ X n ω ∈ randomEnvironmentTwoRayBoundary N ∧
          ∀ m : ℕ, 0 < m → m ≤ n → X m ω ≠ 0) ↔
          ω ∈ (futurePath X 1 ⁻¹' Bright ∪ futurePath X 1 ⁻¹' Bleft)
      simpa [Bright, Bleft, right, left, futurePath, Set.mem_preimage, Set.mem_union] using!
        (integerPath_escapeToTwoRayBoundary_iff_shiftedFutureWallHitUnion
          (Y := fun n ↦ X n ω) (N := N) hstart hstep)
  have hescape_real :
      (escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N)).toReal =
        ∫ z, rowMass z ∂((discreteMatrixKernel p) 0) := by
    calc
      (escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N)).toReal
          = (P 0 : Measure Ω).real
              {ω | ∃ n : ℕ, 0 < n ∧ X n ω ∈ randomEnvironmentTwoRayBoundary N ∧
                  ∀ m : ℕ, 0 < m → m ≤ n → X m ω ≠ 0} := by
                rw [escapeToSetProbability_def, Measure.real_def]
      _ = (P 0 : Measure Ω).real ((futurePath X 1) ⁻¹' Bwall) := by
            exact MeasureTheory.measureReal_congr hescape_ae
      _ = ∫ z, (realizationPathKernel (P := P) (X := X) z).real Bwall
            ∂((discreteMatrixKernel p) 0) := by
              simpa [rowMass, p] using
                futurePathHit_real_eq_pathKernelAverage
                  (p := p) (P := P) (X := X) Bwall hwall_meas (0 : ℤ)
  have hrowMass_one :
      rowMass 1 = F_A P X ({0} : Set ℤ) 1 right := by
    let κ : Measure (ℕ → ℤ) := realizationPathKernel (P := P) (X := X) (1 : ℤ)
    have hBleft_zero_real :
        κ.real Bleft = 0 := by
      simpa [κ, Bleft, left] using
        realizationPathKernel_leftWall_real_eq_zero_from_startOne
          (W := W) (P := P) (X := X) N
    have hBleft_zero :
        κ Bleft = 0 := by
      have hκ_ne_top : κ Bleft ≠ ∞ := by
        change
          ((P 1 : Measure Ω).map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω)) Bleft ≠ ∞
        exact measure_ne_top _ _
      rcases (ENNReal.toReal_eq_zero_iff (κ Bleft)).mp
          (by simpa [Measure.real_def] using hBleft_zero_real) with hzero | htop
      · exact hzero
      · exact False.elim <| hκ_ne_top htop
    have hUnion :
        κ Bwall = κ Bright := by
      refine le_antisymm ?_ (measure_mono (by intro ξ hξ; exact Or.inl hξ))
      calc
        κ Bwall ≤ κ Bright + κ Bleft := measure_union_le _ _
        _ = κ Bright := by simp [hBleft_zero]
    calc
      rowMass 1 = (κ Bwall).toReal := by rfl
      _ = (κ Bright).toReal := by rw [hUnion]
      _ = F_A P X ({0} : Set ℤ) 1 right := by
            simpa [κ, Measure.real_def] using
              realizationPathKernel_real_firstHitPathEvent_eq_F_A
                (p := p) (P := P) (X := X) ({0} : Set ℤ) right (1 : ℤ)
  have hrowMass_negOne :
      rowMass (-1) = F_A P X ({0} : Set ℤ) (-1) left := by
    let κ : Measure (ℕ → ℤ) := realizationPathKernel (P := P) (X := X) (-1 : ℤ)
    have hBright_zero_real :
        κ.real Bright = 0 := by
      simpa [κ, Bright, right] using
        realizationPathKernel_rightWall_real_eq_zero_from_startNegOne
          (W := W) (P := P) (X := X) N
    have hBright_zero :
        κ Bright = 0 := by
      have hκ_ne_top : κ Bright ≠ ∞ := by
        change
          ((P (-1) : Measure Ω).map (fun ω : Ω ↦ fun n : ℕ ↦ X n ω)) Bright ≠ ∞
        exact measure_ne_top _ _
      rcases (ENNReal.toReal_eq_zero_iff (κ Bright)).mp
          (by simpa [Measure.real_def] using hBright_zero_real) with hzero | htop
      · exact hzero
      · exact False.elim <| hκ_ne_top htop
    have hUnion :
        κ Bwall = κ Bleft := by
      refine le_antisymm ?_ (measure_mono (by intro ξ hξ; exact Or.inr hξ))
      calc
        κ Bwall ≤ κ Bright + κ Bleft := measure_union_le _ _
        _ = κ Bleft := by simp [hBright_zero]
    calc
      rowMass (-1) = (κ Bwall).toReal := by rfl
      _ = (κ Bleft).toReal := by rw [hUnion]
      _ = F_A P X ({0} : Set ℤ) (-1) left := by
            simpa [κ, Measure.real_def] using
              realizationPathKernel_real_firstHitPathEvent_eq_F_A
                (p := p) (P := P) (X := X) ({0} : Set ℤ) left (-1 : ℤ)
  have hrow_integral :
      ∫ z, rowMass z ∂((discreteMatrixKernel p) 0) =
        (p 0 1).toReal * rowMass 1 + (p 0 (-1)).toReal * rowMass (-1) := by
    have hnorm_support :
        Function.support (fun z : ℤ ↦ (p 0 z).toReal * ‖rowMass z‖) ⊆ ({-1, 1} : Set ℤ) := by
      intro z hz
      by_cases hz_one : z = 1
      · simp [hz_one]
      · by_cases hz_negOne : z = -1
        · simp [hz_negOne]
        · have hpz : p 0 z = 0 := by
            simp [p, randomEnvironmentTransitionMatrix, hz_one, hz_negOne]
          have : (p 0 z).toReal * ‖rowMass z‖ = 0 := by simp [hpz]
          exact False.elim (hz <| by simpa [this])
    have hnorm :
        Summable (fun z : ℤ ↦ (p 0 z).toReal * ‖rowMass z‖) :=
      summable_of_hasFiniteSupport ((Set.finite_singleton (1 : ℤ)).insert (-1) |>.subset
        (by simpa [Set.pair_comm] using hnorm_support))
    have hsupport :
        ∀ z ∉ ({-1, 1} : Finset ℤ), (p 0 z).toReal * rowMass z = 0 := by
      intro z hz
      have hz_one : z ≠ 1 := by intro hz'; exact hz (by simp [hz'])
      have hz_negOne : z ≠ -1 := by intro hz'; exact hz (by simp [hz'])
      simp [p, randomEnvironmentTransitionMatrix, hz_one, hz_negOne]
    calc
      ∫ z, rowMass z ∂((discreteMatrixKernel p) 0)
          = ∑' z : ℤ, (p 0 z).toReal * rowMass z := by
              exact integral_discreteMatrixKernel_eq_tsum p
                (randomEnvironmentTransitionMatrix_isStochastic W) rowMass (0 : ℤ) hnorm
      _ = (p 0 (-1)).toReal * rowMass (-1) + (p 0 1).toReal * rowMass 1 := by
            rw [tsum_eq_sum hsupport]
            simp [p]
      _ = (p 0 1).toReal * rowMass 1 + (p 0 (-1)).toReal * rowMass (-1) := by ring
  have hrow_conductance_real :
      (conductance (randomEnvironmentConductance W) 0).toReal *
          (escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N)).toReal =
        (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ +
          (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by
    have hcond_ne_zero :
        conductance (randomEnvironmentConductance W) 0 ≠ 0 :=
      ne_of_gt (randomEnvironmentConductance_vertexWeight_pos (W := W) hW 0)
    have hcond_ne_top :
        conductance (randomEnvironmentConductance W) 0 ≠ ∞ :=
      (randomEnvironmentConductance_vertexWeight_lt_top (W := W) hW 0).ne
    have hcond_toReal_ne_zero :
        (conductance (randomEnvironmentConductance W) 0).toReal ≠ 0 := by
      exact ENNReal.toReal_ne_zero.mpr ⟨hcond_ne_zero, hcond_ne_top⟩
    have hrightWeight :
        (p 0 1).toReal =
          (randomEnvironmentEdgeConductance W 0).toReal /
            (conductance (randomEnvironmentConductance W) 0).toReal := by
      simpa [p, conductanceTransitionMatrix_apply, ENNReal.toReal_div, hcond_ne_zero,
        hcond_ne_top] using
        congrArg ENNReal.toReal
          (randomEnvironmentTransitionMatrix_eq_conductanceTransitionMatrix
            (W := W) hW 0 1)
    have hleftWeight :
        (p 0 (-1)).toReal =
          (randomEnvironmentEdgeConductance W (-1)).toReal /
            (conductance (randomEnvironmentConductance W) 0).toReal := by
      simpa [p, conductanceTransitionMatrix_apply, ENNReal.toReal_div, hcond_ne_zero,
        hcond_ne_top] using
        congrArg ENNReal.toReal
          (randomEnvironmentTransitionMatrix_eq_conductanceTransitionMatrix
            (W := W) hW 0 (-1))
    have hmulRight :
        (conductance (randomEnvironmentConductance W) 0).toReal * (p 0 1).toReal =
          (randomEnvironmentEdgeConductance W 0).toReal := by
      rw [hrightWeight]
      field_simp [hcond_toReal_ne_zero]
    have hmulLeft :
        (conductance (randomEnvironmentConductance W) 0).toReal * (p 0 (-1)).toReal =
          (randomEnvironmentEdgeConductance W (-1)).toReal := by
      rw [hleftWeight]
      field_simp [hcond_toReal_ne_zero]
    calc
      (conductance (randomEnvironmentConductance W) 0).toReal *
          (escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N)).toReal
          = (conductance (randomEnvironmentConductance W) 0).toReal *
              ∫ z, rowMass z ∂((discreteMatrixKernel p) 0) := by rw [hescape_real]
      _ =
          (conductance (randomEnvironmentConductance W) 0).toReal *
              ((p 0 1).toReal * rowMass 1 + (p 0 (-1)).toReal * rowMass (-1)) := by
                rw [hrow_integral]
      _ =
          (conductance (randomEnvironmentConductance W) 0).toReal * (p 0 1).toReal * rowMass 1 +
            (conductance (randomEnvironmentConductance W) 0).toReal *
              (p 0 (-1)).toReal * rowMass (-1) := by ring
      _ =
          (randomEnvironmentEdgeConductance W 0).toReal * rowMass 1 +
            (randomEnvironmentEdgeConductance W (-1)).toReal * rowMass (-1) := by
              rw [hmulRight, hmulLeft]
      _ =
          (randomEnvironmentEdgeConductance W 0).toReal *
              F_A P X ({0} : Set ℤ) 1 right +
            (randomEnvironmentEdgeConductance W (-1)).toReal *
              F_A P X ({0} : Set ℤ) (-1) left := by
              rw [hrowMass_one, hrowMass_negOne]
      _ =
          (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ +
            (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by
              rw [rightBoundaryFA_mul_edge_eq_rightPrefixInv (W := W) (P := P) (X := X) hW N,
                leftBoundaryFA_mul_edge_eq_leftPrefixInv (W := W) (P := P) (X := X) hW N,
                add_comm]
  have hleftPrefix_pos : 0 < (randomEnvironmentLeftPrefixSum W N).toReal := by
    have hterm0 :
        0 < (randomEnvironmentLeftSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentLeftSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentLeftSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentLeftSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW i
  have hrightPrefix_pos : 0 < (randomEnvironmentRightPrefixSum W N).toReal := by
    have hterm0 :
        0 < (randomEnvironmentRightSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentRightSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentRightSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentRightSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentRightSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentRightSeriesTerm_ne_top (W := W) hW i
  have hleftInv_ne_top : (randomEnvironmentLeftPrefixSum W N)⁻¹ ≠ ∞ := by
    exact ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.toReal_pos_iff.mp hleftPrefix_pos).1)
  have hrightInv_ne_top : (randomEnvironmentRightPrefixSum W N)⁻¹ ≠ ∞ := by
    exact ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.toReal_pos_iff.mp hrightPrefix_pos).1)
  have hright_sum_ne_top :
      (randomEnvironmentLeftPrefixSum W N)⁻¹ + (randomEnvironmentRightPrefixSum W N)⁻¹ ≠ ∞ := by
    exact (ENNReal.add_ne_top).2 ⟨hleftInv_ne_top, hrightInv_ne_top⟩
  have hprod_ne_top :
      conductance (randomEnvironmentConductance W) 0 *
        escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N) ≠ ∞ := by
    exact ENNReal.mul_ne_top
      (randomEnvironmentConductance_vertexWeight_lt_top (W := W) hW 0).ne
      (measure_ne_top _ _)
  exact (ENNReal.toReal_eq_toReal_iff' hprod_ne_top hright_sum_ne_top).mp <| by
    rw [ENNReal.toReal_add hleftInv_ne_top hrightInv_ne_top,
      ENNReal.toReal_inv, ENNReal.toReal_inv]
    simpa [ENNReal.toReal_mul,
      (randomEnvironmentConductance_vertexWeight_lt_top (W := W) hW 0).ne,
      measure_ne_top _ _] using hrow_conductance_real

/-- The right Solomon series is also the supremum of the shifted
prefix sums `∑_{i < N + 1}` used by the finite-boundary formulas. -/
private theorem randomEnvironment_rightSeries_eq_iSup_prefixSucc (W : RandomEnvironment) :
    R⁺[W] = ⨆ N : ℕ, randomEnvironmentRightPrefixSum W N := by
  -- Proof comment: this is just the same `ℕ`-indexed supremum formula as before, rewritten in
  -- the stable `N + 1` prefix-sum owner used by the corridor identities.
  rw [randomEnvironmentRightSeries_def]
  simpa [randomEnvironmentRightPrefixSum] using
    (ENNReal.tsum_eq_iSup_nat'
      (f := randomEnvironmentRightSeriesTerm W)
      (N := fun n ↦ n + 1)
      (by simpa using tendsto_add_atTop_nat 1))

/-- The left Solomon series is also the supremum of the shifted prefix
sums `∑_{i < N + 1}` used by the finite-boundary formulas. -/
private theorem randomEnvironment_leftSeries_eq_iSup_prefixSucc (W : RandomEnvironment) :
    R⁻[W] = ⨆ N : ℕ, randomEnvironmentLeftPrefixSum W N := by
  -- Proof comment: rewrite the textbook left series by the same shifted finite prefixes that
  -- appear in the two-ray exit-ratio formulas.
  rw [randomEnvironmentLeftSeries_def]
  simpa [randomEnvironmentLeftPrefixSum] using
    (ENNReal.tsum_eq_iSup_nat'
      (f := randomEnvironmentLeftSeriesTerm W)
      (N := fun n ↦ n + 1)
      (by simpa using tendsto_add_atTop_nat 1))

/-- For an elliptic environment, the effective resistance from `0` to infinity is the parallel
combination of the left and right resistance series. -/
theorem randomEnvironment_effectiveResistanceToInfinity_eq_parallel
    (hW : W.IsElliptic) :
    effectiveResistanceToInfinity (randomEnvironmentConductance W) P X 0 =
      ((R⁻[W])⁻¹ + (R⁺[W])⁻¹)⁻¹ := by
  rw [effectiveResistanceToInfinity,
    randomEnvironment_conductance_eq_iInf_escape
      (W := W) (P := P) (X := X) hW]
  -- Proof comment: the remaining task is now purely finite-dimensional. For each cutoff `N`, one
  -- must compute the escape-to-two-ray term on `[-(N + 1), N + 1]` as the parallel sum of the
  -- left and right path conductances, then pass from the partial sums to `R⁻[W]` and `R⁺[W]`.
  have hcond_ne_zero :
      conductance (randomEnvironmentConductance W) 0 ≠ 0 :=
    ne_of_gt (randomEnvironmentConductance_vertexWeight_pos (W := W) hW 0)
  have hcond_ne_top :
      conductance (randomEnvironmentConductance W) 0 ≠ ∞ :=
    (randomEnvironmentConductance_vertexWeight_lt_top (W := W) hW 0).ne
  rw [ENNReal.mul_iInf_of_ne hcond_ne_zero hcond_ne_top]
  have hboundary :
      (⨅ N : ℕ,
          conductance (randomEnvironmentConductance W) 0 *
            escapeToSetProbability P X 0 (randomEnvironmentTwoRayBoundary N))
        =
      ⨅ N : ℕ,
        (randomEnvironmentLeftPrefixSum W N)⁻¹ + (randomEnvironmentRightPrefixSum W N)⁻¹ := by
    refine iInf_congr ?_
    intro N
    simpa using
      twoRayBoundaryConductance_mul_escape_eq_prefixInvSum
        (W := W) (P := P) (X := X) hW N
  rw [hboundary]
  have hleftPrefix_mono : Monotone (fun N : ℕ ↦ randomEnvironmentLeftPrefixSum W N) := by
    intro M N hMN
    exact Finset.sum_le_sum_of_subset
      (Finset.range_subset_range.2 (Nat.succ_le_succ hMN))
  have hrightPrefix_mono : Monotone (fun N : ℕ ↦ randomEnvironmentRightPrefixSum W N) := by
    intro M N hMN
    exact Finset.sum_le_sum_of_subset
      (Finset.range_subset_range.2 (Nat.succ_le_succ hMN))
  have hsum_iInf :
      (⨅ N : ℕ, (randomEnvironmentLeftPrefixSum W N)⁻¹) +
          (⨅ N : ℕ, (randomEnvironmentRightPrefixSum W N)⁻¹)
        =
      ⨅ N : ℕ, (randomEnvironmentLeftPrefixSum W N)⁻¹ +
          (randomEnvironmentRightPrefixSum W N)⁻¹ := by
    exact ENNReal.iInf_add_iInf fun i j ↦ by
      refine ⟨max i j, ?_⟩
      exact add_le_add
        (ENNReal.inv_le_inv' (hleftPrefix_mono (le_max_left i j)))
        (ENNReal.inv_le_inv' (hrightPrefix_mono (le_max_right i j)))
  rw [← hsum_iInf, ← ENNReal.inv_iSup (fun N : ℕ ↦ randomEnvironmentLeftPrefixSum W N),
    ← ENNReal.inv_iSup (fun N : ℕ ↦ randomEnvironmentRightPrefixSum W N),
    randomEnvironment_leftSeries_eq_iSup_prefixSucc,
    randomEnvironment_rightSeries_eq_iSup_prefixSucc]

/-- After transporting the RWRE realization to the conductance walk,
the effective-conductance criterion characterizes recurrence of the state `0`. -/
theorem randomEnvironment_recurrent_zero_iff_conductance_zero
    (hW : W.IsElliptic) :
    IsRecurrentState P X 0 ↔
      effectiveConductanceToInfinity (randomEnvironmentConductance W) P X 0 = 0 := by
  exact
    @isRecurrentState_iff_effectiveConductanceToInfinity_eq_zero _ _ _ _ _
      (randomEnvironmentConductance W) P X 0
      (conductanceTransitionMatrix (randomEnvironmentConductance W))
      (randomEnvironmentConductance_isRandomWalkWithWeights hW)
      (isMarkovProcessRealization_randomEnvironmentConductance
        (W := W) (P := P) (X := X) hW)

/-- Recurrence of the state `0` is equivalently infinite effective
resistance in the environment-derived conductance network. -/
theorem randomEnvironment_recurrent_zero_iff_resistance_top
    (hW : W.IsElliptic) :
    IsRecurrentState P X 0 ↔
      effectiveResistanceToInfinity (randomEnvironmentConductance W) P X 0 = ∞ := by
  -- Proof comment: combine the local recurrence/effective-conductance criterion with the owner
  -- equivalence between zero effective conductance and infinite effective resistance.
  rw [randomEnvironment_recurrent_zero_iff_conductance_zero
    (W := W) (P := P) (X := X) hW]
  exact
    effectiveConductanceToInfinity_eq_zero_iff_resistance_eq_top
      (C := randomEnvironmentConductance W) (P := P) (X := X) (x₁ := 0)

/-- If at least one Solomon series is finite, then irreducibility and
the finite parallel-resistance expression force every state to be transient. -/
private theorem randomEnvironment_allStatesTransient_of_oneSeries_finite
    (hW : W.IsElliptic) (hfinite : R⁻[W] < ∞ ∨ R⁺[W] < ∞) :
    ∀ k : ℤ, IsTransientState P X k := by
  rcases randomEnvironment_recurrent_or_allStatesTransient (W := W) (P := P) (X := X) hW with
    hrec | htrans
  · -- Proof comment: if the chain were recurrent, state `0` would have infinite effective
    -- resistance, contradicting the already-stated parallel formula together with one finite
    -- branch series.
    have hres_lt_top :
        effectiveResistanceToInfinity (randomEnvironmentConductance W) P X 0 < ∞ := by
      rw [randomEnvironment_effectiveResistanceToInfinity_eq_parallel (W := W) (P := P) (X := X) hW]
      exact randomEnvironment_parallelResistance_lt_top_of_oneSeries_lt_top
        (W := W) hW hfinite
    have hrec0 : IsRecurrentState P X 0 := hrec 0
    have hres_top :
        effectiveResistanceToInfinity (randomEnvironmentConductance W) P X 0 = ∞ :=
      (randomEnvironment_recurrent_zero_iff_resistance_top
        (W := W) (P := P) (X := X) hW).1 hrec0
    exact False.elim ((ne_of_lt hres_lt_top) hres_top)
  · exact htrans

/-- If both Solomon series diverge, then the bridge resistance formula
specializes to infinite effective resistance at `0`. -/
private theorem randomEnvironment_resistance_top_of_bothSeries_top
    (hW : W.IsElliptic) (hleft : R⁻[W] = ∞) (hright : R⁺[W] = ∞) :
    effectiveResistanceToInfinity (randomEnvironmentConductance W) P X 0 = ∞ := by
  -- Proof comment: substitute the divergent series values into the parallel-resistance formula.
  rw [randomEnvironment_effectiveResistanceToInfinity_eq_parallel (W := W) (P := P) (X := X) hW,
    hleft, hright]
  simp

/-- If the RWRE is recurrent at the origin, then every integer is hit
almost surely from `0`. -/
theorem randomEnvironmentHitsEveryInteger_of_recurrent
    (hW : W.IsElliptic) (hrec : IsRecurrentMarkovChain P X) (k : ℤ) :
    everHitsProbability P X 0 k = 1 := by
  -- Proof comment: `hrec` already gives recurrence of the base state `0`, and Theorem 17.35
  -- upgrades the explicit positive communication probability from `0` to `k` to probability one.
  have hrec0 : IsRecurrentState P X 0 := hrec 0
  have hhitPos : 0 < everHitsProbability P X 0 k :=
    randomEnvironmentEverHitsProbability_pos_from_zero
      (W := W) (P := P) (X := X) hW k
  exact
    _root_.ProbabilityTheory.IsRecurrentState.hit_prob_eq_one
      (κ := fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n)
      (P := P) (X := X) hrec0 hhitPos

/-- Irreducibility upgrades recurrence of the origin to recurrence of
the whole elliptic RWRE on `ℤ`. -/
private theorem randomEnvironment_recurrent_of_recurrentZero
    (hW : W.IsElliptic) (hrec0 : IsRecurrentState P X 0) :
    IsRecurrentMarkovChain P X := by
  intro k
  -- Proof comment: Theorem 17.35 transports recurrence from `0` to any state that is hit from
  -- `0` with positive probability, and the monotone-path helper provides that positivity.
  exact
    _root_.ProbabilityTheory.IsRecurrentState.of_hit_pos
      (κ := fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n)
      (P := P) (X := X) hrec0
      (randomEnvironmentEverHitsProbability_pos_from_zero
        (W := W) (P := P) (X := X) hW k)

/-- The positive-time hit event of a fixed state is measurable. -/
private theorem measurableSet_exists_pos_eq
    (W : RandomEnvironment) (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (x : ℤ) :
    MeasurableSet {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} := by
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X :=
    inferInstance
  classical
  let A : ℕ → Set Ω := fun n ↦ if 0 < n then X n ⁻¹' ({x} : Set ℤ) else ∅
  have hA :
      {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} = ⋃ n : ℕ, A n := by
    ext ω
    simp [A]
  rw [hA]
  refine MeasurableSet.iUnion ?_
  intro n
  by_cases hn : 0 < n
  · simpa [A, hn] using
      (hReal.measurable_process n) (MeasurableSet.singleton x)
  · simp [A, hn]

/-- If the ever-hit probability of `x` from `0` is `1`,
then the walk hits `x` at a positive time almost surely. -/
private theorem ae_exists_pos_eq_of_everHitsProbability_eq_one
    (W : RandomEnvironment) (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (x : ℤ) (hhit : everHitsProbability P X 0 x = 1) :
    ∀ᵐ ω ∂(P 0 : Measure Ω), ∃ n : ℕ, 0 < n ∧ X n ω = x := by
  -- Proof comment: rewrite `F[P, X]` as the probability of the positive-time hit event and then
  -- convert probability one into an almost-sure statement.
  let E : Set Ω := {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x}
  have hE_meas : MeasurableSet E := measurableSet_exists_pos_eq W P X x
  apply (mem_ae_iff_prob_eq_one hE_meas).2
  exact ENNReal.toReal_eq_one_iff _ |>.mp <|
    by simpa [E, everHitsProbability_def, Measure.real_def] using hhit

/-- If every integer has ever-hit probability `1` from `0`,
then almost every path hits every positive and negative integer at some positive time. -/
private theorem ae_hitsEveryInteger_of_forall_everHitsProbability_eq_one
    (W : RandomEnvironment) (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (hhit : ∀ k : ℤ, everHitsProbability P X 0 k = 1) :
    ∀ᵐ ω ∂(P 0 : Measure Ω),
      (∀ m : ℕ, ∃ n : ℕ, X n ω = -((m : ℤ))) ∧
        ∀ m : ℕ, ∃ n : ℕ, X n ω = m := by
  -- Proof comment: upgrade the one-state almost-sure hit statement to all integers by taking the
  -- countable intersection over `ℕ` on the positive and negative sides separately.
  have hneg :
      ∀ᵐ ω ∂(P 0 : Measure Ω), ∀ m : ℕ, ∃ n : ℕ, 0 < n ∧ X n ω = -((m : ℤ)) := by
    rw [ae_all_iff]
    intro m
    exact ae_exists_pos_eq_of_everHitsProbability_eq_one W P X (-((m : ℤ))) (hhit (-((m : ℤ))))
  have hpos :
      ∀ᵐ ω ∂(P 0 : Measure Ω), ∀ m : ℕ, ∃ n : ℕ, 0 < n ∧ X n ω = m := by
    rw [ae_all_iff]
    intro m
    exact ae_exists_pos_eq_of_everHitsProbability_eq_one W P X m (hhit m)
  filter_upwards [hneg, hpos] with ω hnegω hposω
  constructor
  · intro m
    rcases hnegω m with ⟨n, -, hn⟩
    exact ⟨n, hn⟩
  · intro m
    rcases hposω m with ⟨n, -, hn⟩
    exact ⟨n, hn⟩

/-- In an elliptic recurrent RWRE on `ℤ`, almost every path hits every
integer. -/
theorem randomEnvironmentHitsEveryInteger_ae_of_recurrent
    (hW : W.IsElliptic) (hrec : IsRecurrentMarkovChain P X) :
    ∀ᵐ ω ∂(P 0 : Measure Ω),
      (∀ m : ℕ, ∃ n : ℕ, X n ω = -((m : ℤ))) ∧
        ∀ m : ℕ, ∃ n : ℕ, X n ω = m := by
  -- Proof comment: the recurrent bridge proved above turns every integer into a hit-probability
  -- one state, and the countable-intersection helper packages these pointwise statements.
  refine ae_hitsEveryInteger_of_forall_everHitsProbability_eq_one W P X ?_
  intro k
  exact randomEnvironmentHitsEveryInteger_of_recurrent W P X hW hrec k

/-- In an elliptic environment, the two-sided divergent Solomon regime
should imply almost-sure hits of every integer. This packages the exact AE event consumed by the
oscillation endgame. -/
theorem randomEnvironmentHitsEveryInteger_ae_of_bothSeries_eq_top
    (hW : W.IsElliptic) (hleft : R⁻[W] = ∞) (hright : R⁺[W] = ∞) :
    ∀ᵐ ω ∂(P 0 : Measure Ω),
      (∀ m : ℕ, ∃ n : ℕ, X n ω = -((m : ℤ))) ∧
        ∀ m : ℕ, ∃ n : ℕ, X n ω = m := by
  have hresTop :
      effectiveResistanceToInfinity (randomEnvironmentConductance W) P X 0 = ∞ :=
    randomEnvironment_resistance_top_of_bothSeries_top
      (W := W) (P := P) (X := X) hW hleft hright
  have hrec0 : IsRecurrentState P X 0 := by
    -- Proof comment: the new local wrapper packages the conductance-walk transport and the
    -- recurrence criterion into the exact RWRE statement needed here.
    exact
      (randomEnvironment_recurrent_zero_iff_resistance_top
        (W := W) (P := P) (X := X) hW).2 hresTop
  have hrec : IsRecurrentMarkovChain P X :=
    randomEnvironment_recurrent_of_recurrentZero (W := W) (P := P) (X := X) hW hrec0
  -- Proof comment: once recurrence is recovered, the previously established AE hitting theorem
  -- applies verbatim.
  exact randomEnvironmentHitsEveryInteger_ae_of_recurrent W P X hW hrec

/-- If the `(k + 1)`st entrance time into `x` is finite, then the `k`th
entrance time is already finite. -/
private theorem iteratedEntranceTime_finite_of_succ_finite
    {E : Type*} (Y : ℕ → Ω → E) (x : E) (ω : Ω) (k : ℕ+)
    (hfin : (iteratedEntranceTime Y x (k + 1)) ω < ⊤) :
    (iteratedEntranceTime Y x k) ω < ⊤ := by
  by_contra hk
  have hktop : (iteratedEntranceTime Y x k) ω = ⊤ := top_unique (le_of_not_gt hk)
  have hempty :
      ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | (iteratedEntranceTime Y x k) ω < n ∧ Y n ω = x}) = ∅ := by
    ext a
    constructor
    · rintro ⟨n, hn, rfl⟩
      simp [hktop] at hn
    · simp
  -- Proof comment: if the previous entrance time is already `⊤`, the successor search set is
  -- empty, so the successor entrance time cannot be finite.
  rw [iteratedEntranceTime_succ, hempty] at hfin
  simpa using hfin

/-- Once some iterated entrance time into `x` is `⊤`, only finitely many
times can satisfy `Y n = x`. -/
private theorem finiteVisits_of_iteratedEntranceTime_eq_top
    {E : Type*} (Y : ℕ → Ω → E) (x : E) (ω : Ω) (k : ℕ+)
    (hk : (iteratedEntranceTime Y x k) ω = ⊤) :
    Set.Finite {n : ℕ | Y n ω = x} := by
  induction k using PNat.recOn generalizing ω with
  | one =>
      have hNoPosHit : ∀ n : ℕ, 0 < n → Y n ω ≠ x := by
        intro n hn hnx
        have hhit : hittingAfter Y ({x} : Set E) 1 ω < ⊤ :=
          (hittingAfter_singleton_lt_top_iff Y x ω).2 ⟨n, hn, hnx⟩
        have : (iteratedEntranceTime Y x 1) ω < ⊤ := by simpa [iteratedEntranceTime_one] using! hhit
        exact (ne_of_lt this) hk |> False.elim
      let S : Set ℕ := {n : ℕ | Y n ω = x}
      have hsubset : S ⊆ ({0} : Set ℕ) := by
        intro n hn
        by_cases hzero : n = 0
        · simpa [S, hzero]
        · exfalso
          exact hNoPosHit n (Nat.pos_of_ne_zero hzero) (by simpa [S] using hn)
      -- Proof comment: if the first entrance time is `⊤`, then only the time-`0` visit can remain.
      exact Set.Finite.subset (by simpa using (Set.finite_singleton 0)) hsubset
  | succ k ih =>
      by_cases hkprev : (iteratedEntranceTime Y x k) ω = ⊤
      · -- Proof comment: if the earlier entrance time is already `⊤`, the induction hypothesis
        -- already bounds all visits.
        exact ih ω hkprev
      · let N : ℕ := ENat.toNat ((iteratedEntranceTime Y x k) ω)
        have hTailEmpty :
            {n : ℕ | (iteratedEntranceTime Y x k) ω < n ∧ Y n ω = x} = ∅ := by
          ext n
          constructor
          · intro hn
            have hlt :
                (iteratedEntranceTime Y x (k + 1)) ω < ⊤ := by
              rw [iteratedEntranceTime_succ]
              exact lt_of_le_of_lt (sInf_le ⟨n, hn, rfl⟩) (by simp)
            exact False.elim ((ne_of_lt hlt) hk)
          · simp
        have hsubset : {n : ℕ | Y n ω = x} ⊆ Set.Iic N := by
          intro n hn
          by_cases hle : n ≤ N
          · exact hle
          · have hNlt : N < n := lt_of_not_ge hle
            have hτlt : (iteratedEntranceTime Y x k) ω < n := by
              have hNlt' : ((N : ℕ) : ℕ∞) < n := by
                exact_mod_cast hNlt
              simpa [N, ENat.natCast_toNat hkprev] using hNlt'
            have : n ∈ ({n : ℕ | (iteratedEntranceTime Y x k) ω < n ∧ Y n ω = x} : Set ℕ) := ⟨hτlt, hn⟩
            simpa [hTailEmpty] using this
        -- Proof comment: if the `(k + 1)`st entrance never occurs, every hit lies before the
        -- finite time `τ_x^k`.
        exact Set.Finite.subset (by simpa using (Set.finite_Iic N)) hsubset

/-- Under `P 0`, a transient state `y` is visited only finitely many
times almost surely. -/
private theorem randomEnvironmentFiniteVisits_ae_of_transientState
    {κ : ℕ → Kernel ℤ ℤ}
    [IsMarkovProcessRealization κ P X]
    (y : ℤ) (hy : IsTransientState P X y) :
    ∀ᵐ ω ∂(P 0 : Measure Ω), Set.Finite {n : ℕ | X n ω = y} := by
  let entranceIndex : ℕ → ℕ+ := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
  let A : ℕ → Set Ω := fun n ↦ {ω | (iteratedEntranceTime X y (entranceIndex n)) ω < ⊤}
  let All : Set Ω := ⋂ n : ℕ, A n
  have hA_anti : Antitone A := by
    intro m n hmn
    induction hmn with
    | refl =>
        intro ω hω
        exact hω
    | @step n hmn ih =>
        intro ω hω
        have hprev :
            (iteratedEntranceTime X y (entranceIndex n)) ω < ⊤ :=
          iteratedEntranceTime_finite_of_succ_finite X y ω (entranceIndex n) hω
        exact ih hprev
  have hA_formula :
      ∀ n : ℕ,
        (P 0 : Measure Ω) (A n) =
          ENNReal.ofReal (everHitsProbability P X 0 y * everHitsProbability P X y y ^ n) := by
    intro n
    have hreal :
        (P 0 : Measure Ω).real (A n) =
          everHitsProbability P X 0 y * everHitsProbability P X y y ^ (entranceIndex n).natPred := by
      simpa [A, entranceIndex] using
        (probReal_iteratedEntranceTime_lt_top
          (κ := κ)
          (P := P) (X := X) 0 y (entranceIndex n))
    -- Proof comment: the public iterated-entrance formula packages each `n`th entrance event as
    -- one factor of the transient return probability.
    calc
      (P 0 : Measure Ω) (A n) = ENNReal.ofReal ((P 0 : Measure Ω).real (A n)) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal]
        exact measure_ne_top _ _
      _ = ENNReal.ofReal (everHitsProbability P X 0 y * everHitsProbability P X y y ^ n) := by
        simpa [entranceIndex] using congrArg ENNReal.ofReal hreal
  have htail_tendsto :
      Tendsto (fun n ↦ (P 0 : Measure Ω) (A n)) atTop (nhds 0) := by
    have hy_nonneg : 0 ≤ everHitsProbability P X y y := measureReal_nonneg
    have hy_pow :
        Tendsto (fun n : ℕ ↦ everHitsProbability P X y y ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hy_nonneg hy
    have hprod :
        Tendsto (fun n : ℕ ↦ everHitsProbability P X 0 y * everHitsProbability P X y y ^ n) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hy_pow)
    have hofReal :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal (everHitsProbability P X 0 y * everHitsProbability P X y y ^ n))
          atTop (nhds 0) :=
      by simpa using! (ENNReal.continuous_ofReal.tendsto 0).comp hprod
    have hA_eq :
        (fun n ↦ (P 0 : Measure Ω) (A n)) =
          fun n ↦ ENNReal.ofReal (everHitsProbability P X 0 y * everHitsProbability P X y y ^ n) := by
      funext n
      exact hA_formula n
    simpa [hA_eq] using hofReal
  have hAll_le : ∀ n : ℕ, (P 0 : Measure Ω) All ≤ (P 0 : Measure Ω) (A n) := by
    intro n
    exact measure_mono (by
      intro ω hω
      exact Set.mem_iInter.1 hω n)
  have hAll_zero_le : (P 0 : Measure Ω) All ≤ 0 := by
    -- Proof comment: the infinite-entrance event sits inside every geometric tail event `A n`,
    -- and those tail masses tend to `0`.
    exact le_of_tendsto_of_tendsto'
      tendsto_const_nhds htail_tendsto hAll_le
  have hAll_zero : (P 0 : Measure Ω) All = 0 := le_antisymm hAll_zero_le bot_le
  have hAll_ae : Allᶜ ∈ ae (P 0 : Measure Ω) := compl_mem_ae_iff.2 hAll_zero
  filter_upwards [hAll_ae] with ω hω
  have hstop : ∃ n : ℕ, (iteratedEntranceTime X y (entranceIndex n)) ω = ⊤ := by
    simpa [All, A, entranceIndex, lt_top_iff_ne_top] using hω
  rcases hstop with ⟨n, hn⟩
  exact finiteVisits_of_iteratedEntranceTime_eq_top X y ω (entranceIndex n) hn

/-- If every state is transient, then almost every realized RWRE path
visits each state only finitely many times. -/
private theorem randomEnvironmentFiniteVisits_ae_of_allStatesTransient
    {κ : ℕ → Kernel ℤ ℤ}
    [IsMarkovProcessRealization κ P X]
    (hall : ∀ k : ℤ, IsTransientState P X k) :
    ∀ᵐ ω ∂(P 0 : Measure Ω), ∀ k : ℤ, Set.Finite {n : ℕ | X n ω = k} := by
  -- Proof comment: apply the single-state transient finite-visits bridge countably many times.
  rw [ae_all_iff]
  intro k
  exact randomEnvironmentFiniteVisits_ae_of_transientState
    (κ := κ) (P := P) (X := X) k (hall k)

/-- If at least one Solomon series is finite, then almost every RWRE
path eventually chooses one direction and tends to `-∞` or `+∞`. -/
private theorem randomEnvironmentEventuallyDirectional_ae_of_oneSeries_finite
    (hW : W.IsElliptic) (hfinite : R⁻[W] < ∞ ∨ R⁺[W] < ∞) :
    ∀ᵐ ω ∂(P 0 : Measure Ω),
      Tendsto (fun n ↦ X n ω) atTop atBot ∨ Tendsto (fun n ↦ X n ω) atTop atTop := by
  have htrans : ∀ k : ℤ, IsTransientState P X k :=
    randomEnvironment_allStatesTransient_of_oneSeries_finite (W := W) (P := P) (X := X) hW hfinite
  have hfiniteVisits :
      ∀ᵐ ω ∂(P 0 : Measure Ω), ∀ k : ℤ, Set.Finite {n : ℕ | X n ω = k} :=
    randomEnvironmentFiniteVisits_ae_of_allStatesTransient
      (κ := fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n)
      (P := P) (X := X) htrans
  have hstep :
      ∀ᵐ ω ∂(P 0 : Measure Ω),
        ∀ n : ℕ, X (n + 1) ω = X n ω + 1 ∨ X (n + 1) ω = X n ω - 1 :=
    randomEnvironmentWalk_ae_nearestNeighbor (P := P) (X := X) W 0
  filter_upwards [hfiniteVisits, hstep] with ω hfiniteω hstepω
  -- Proof comment: once every state is visited only finitely often, the deterministic
  -- nearest-neighbor endgame forces one of the two directional limits.
  exact integerPath_tendsto_atBot_or_atTop_of_finiteVisits
    (Y := fun n ↦ X n ω) hstepω hfiniteω

/-- The left Solomon series is strictly positive because its zeroth
term is the empty product `1`. -/
private theorem randomEnvironmentLeftSeries_pos (W : RandomEnvironment) :
    0 < R⁻[W] := by
  rw [randomEnvironmentLeftSeries_def]
  exact lt_of_lt_of_le (by simp [randomEnvironmentLeftSeriesTerm]) (ENNReal.le_tsum 0)

/-- Ellipticity makes the right Solomon series strictly positive because
its zeroth term is the positive local ratio `ρ[W](0)`. -/
private theorem randomEnvironmentRightSeries_pos
    (hW : W.IsElliptic) :
    0 < R⁺[W] := by
  rw [randomEnvironmentRightSeries_def]
  exact lt_of_lt_of_le
    (randomEnvironmentRightSeriesTerm_pos (W := W) hW 0)
    (ENNReal.le_tsum 0)

/-- Once both branch series are positive and at least one is finite, the
two Solomon directional ratios are complementary. -/
private theorem solomonDirectionalSeriesRatio_compl
    {toward away : ℝ≥0∞}
    (htoward_pos : 0 < toward) (haway_pos : 0 < away)
    (hfinite : toward < ∞ ∨ away < ∞) :
    1 - solomonDirectionalSeriesRatio toward away =
      solomonDirectionalSeriesRatio away toward := by
  rcases hfinite with htoward_fin | haway_fin
  · by_cases haway_top : away = ∞
    · -- Proof comment: if the opposite branch is infinite while the current branch is finite,
      -- then the current directional ratio is `0` and the opposite one is `1`.
      rw [solomonDirectionalSeriesRatio_eq_one haway_top,
        solomonDirectionalSeriesRatio_eq_div htoward_fin]
      simp [haway_top]
    · -- Proof comment: when both branch series are finite, the two quotients sum to `1`.
      have haway_fin : away < ∞ := lt_top_iff_ne_top.mpr haway_top
      have hsum_ne_top : toward + away ≠ ∞ :=
        (ENNReal.add_ne_top).2 ⟨htoward_fin.ne, haway_fin.ne⟩
      have hsum_ne_zero : toward + away ≠ 0 := by
        exact ne_of_gt (lt_of_lt_of_le htoward_pos (le_add_of_nonneg_right zero_le))
      have hsum_ne_top' : away + toward ≠ ∞ := by
        simpa [add_comm] using hsum_ne_top
      have hsum_ne_zero' : away + toward ≠ 0 := by
        simpa [add_comm] using hsum_ne_zero
      rw [solomonDirectionalSeriesRatio_eq_div htoward_fin,
        solomonDirectionalSeriesRatio_eq_div haway_fin]
      refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top htoward_fin.ne hsum_ne_zero') ?_
      rw [add_comm toward away, ← ENNReal.add_div]
      simpa [hsum_ne_zero', hsum_ne_top'] using
        (ENNReal.div_self hsum_ne_zero' hsum_ne_top').symm
  · by_cases htoward_top : toward = ∞
    · -- Proof comment: this is the symmetric one-infinite-branch case.
      rw [solomonDirectionalSeriesRatio_eq_one htoward_top,
        solomonDirectionalSeriesRatio_eq_div haway_fin]
      simp [htoward_top]
    · -- Proof comment: the genuinely finite case is symmetric in the two branches.
      have htoward_fin : toward < ∞ := lt_top_iff_ne_top.mpr htoward_top
      have hsum_ne_top : away + toward ≠ ∞ :=
        (ENNReal.add_ne_top).2 ⟨haway_fin.ne, htoward_fin.ne⟩
      have hsum_ne_zero : away + toward ≠ 0 := by
        exact ne_of_gt (lt_of_lt_of_le haway_pos (le_add_of_nonneg_right zero_le))
      rw [solomonDirectionalSeriesRatio_eq_div htoward_fin,
        solomonDirectionalSeriesRatio_eq_div haway_fin]
      refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top htoward_fin.ne hsum_ne_zero) ?_
      rw [add_comm toward away, ← ENNReal.add_div]
      simpa [hsum_ne_zero, hsum_ne_top] using
        (ENNReal.div_self hsum_ne_zero hsum_ne_top).symm

/-- A path on `ℤ` that tends to `-∞` is globally bounded above. This
is the deterministic compactness substitute needed before comparing the `-∞` event with fixed
two-ray exit events. -/
private theorem integerPath_bddAbove_of_tendsto_atBot
    (Y : ℕ → ℤ) (hbot : Tendsto Y atTop atBot) :
    ∃ M : ℤ, ∀ n : ℕ, Y n < M := by
  rcases (tendsto_atTop_atBot.1 hbot) 0 with ⟨N, hN⟩
  let S : ℕ := Finset.sum (Finset.range N) fun i ↦ Int.natAbs (Y i) + 1
  refine ⟨((S : ℕ) : ℤ) + 1, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · -- Proof comment: after the tail index, the path is already below `0`, hence below the
    -- positive bound `S + 1`.
    have htail : Y n ≤ 0 := hN n hn
    have hpos : (0 : ℤ) < ((S : ℕ) : ℤ) + 1 := by
      positivity
    exact lt_of_le_of_lt htail hpos
  · -- Proof comment: on the finite prefix, the crude sum of absolute values dominates every
    -- visited state.
    have hn' : n < N := lt_of_not_ge hn
    have hprefix :
        (Int.natAbs (Y n) + 1 : ℕ) ≤ S := by
      dsimp [S]
      exact Finset.single_le_sum
        (f := fun i ↦ Int.natAbs (Y i) + 1)
        (fun i hi ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hn')
    have hnatAbs : Y n < (((Int.natAbs (Y n) + 1 : ℕ) : ℤ)) := by
      by_cases hnonneg : 0 ≤ Y n
      · have hcast : (((Int.natAbs (Y n) : ℕ) : ℤ)) = Y n := by
          exact_mod_cast (Int.natAbs_of_nonneg hnonneg)
        rw [show (((Int.natAbs (Y n) + 1 : ℕ) : ℤ)) = (((Int.natAbs (Y n) : ℕ) : ℤ)) + 1 by norm_num,
          hcast]
        omega
      · have hneg : Y n < 0 := lt_of_not_ge hnonneg
        have hcast : (((Int.natAbs (Y n) : ℕ) : ℤ)) = -Y n := by
          simpa using (Int.ofNat_natAbs_of_nonpos (le_of_lt hneg))
        rw [show (((Int.natAbs (Y n) + 1 : ℕ) : ℤ)) = (((Int.natAbs (Y n) : ℕ) : ℤ)) + 1 by norm_num,
          hcast]
        omega
    calc
      Y n < (((Int.natAbs (Y n) + 1 : ℕ) : ℤ)) := hnatAbs
      _ ≤ (S : ℤ) := by
            exact_mod_cast hprefix
      _ < ((S : ℕ) : ℤ) + 1 := by
            omega

/-- A path on `ℤ` that tends to `+∞` is globally bounded below. This
is the positive-direction companion to `integerPath_bddAbove_of_tendsto_atBot`. -/
private theorem integerPath_bddBelow_of_tendsto_atTop
    (Y : ℕ → ℤ) (htop : Tendsto Y atTop atTop) :
    ∃ M : ℤ, ∀ n : ℕ, M < Y n := by
  have htail1 : ∀ᶠ n in atTop, (1 : ℤ) ≤ Y n := (tendsto_atTop.1 htop) 1
  rcases Filter.eventually_atTop.1 htail1 with ⟨N, hN⟩
  let S : ℕ := Finset.sum (Finset.range N) fun i ↦ Int.natAbs (Y i) + 1
  refine ⟨-(((S : ℕ) : ℤ) + 1), ?_⟩
  intro n
  by_cases hn : N ≤ n
  · -- Proof comment: after the tail index, the path is already above `0`, hence above the
    -- negative bound `-(S + 1)`.
    have htail : (0 : ℤ) < Y n := by
      have htail' : (1 : ℤ) ≤ Y n := hN n hn
      omega
    have hneg : -(((S : ℕ) : ℤ) + 1) < (0 : ℤ) := by
      omega
    exact lt_trans hneg htail
  · -- Proof comment: on the finite prefix, the same absolute-value sum bounds the path from
    -- below.
    have hn' : n < N := lt_of_not_ge hn
    have hprefix :
        (Int.natAbs (Y n) + 1 : ℕ) ≤ S := by
      dsimp [S]
      exact Finset.single_le_sum
        (f := fun i ↦ Int.natAbs (Y i) + 1)
        (fun i hi ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hn')
    have hnatAbs : -(((Int.natAbs (Y n) : ℕ) : ℤ)) ≤ Y n := by
      by_cases hnonneg : 0 ≤ Y n
      · have hcast : (((Int.natAbs (Y n) : ℕ) : ℤ)) = Y n := by
          exact_mod_cast (Int.natAbs_of_nonneg hnonneg)
        rw [hcast]
        omega
      · have hneg : Y n < 0 := lt_of_not_ge hnonneg
        have hcast : (((Int.natAbs (Y n) : ℕ) : ℤ)) = -Y n := by
          simpa using (Int.ofNat_natAbs_of_nonpos (le_of_lt hneg))
        rw [hcast]
        omega
    have hprefixZ : (((Int.natAbs (Y n) + 1 : ℕ) : ℤ)) ≤ (S : ℤ) := by
      exact_mod_cast hprefix
    have hsum_lt : -(((S : ℕ) : ℤ) + 1) < -(((Int.natAbs (Y n) : ℕ) : ℤ)) := by
      omega
    exact lt_of_lt_of_le hsum_lt hnatAbs

/-- If a nearest-neighbor integer path started at `0` stays strictly
below `N + 1` and tends to `-∞`, then its first exit from the symmetric corridor
`[-(N + 1), N + 1]` occurs at the left boundary. -/
private theorem integerPath_hitsLeftBoundary_before_right_of_bddAbove_and_tendsto_atBot
    (Y : ℕ → ℤ) (N : ℕ) (hstart : Y 0 = 0)
    (hstep : ∀ n : ℕ, Y (n + 1) = Y n + 1 ∨ Y (n + 1) = Y n - 1)
    (hbounded : ∀ n : ℕ, Y n < ((N + 1 : ℕ) : ℤ))
    (hbot : Tendsto Y atTop atBot) :
    ∃ n : ℕ, Y n = -((N + 1 : ℕ) : ℤ) ∧
      ∀ m < n, Y m ∉ ({-((N + 1 : ℕ) : ℤ), ((N + 1 : ℕ) : ℤ)} : Set ℤ) := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  have hS_nonempty : {n : ℕ | 0 < n ∧ Y n ≤ left}.Nonempty := by
    rcases (tendsto_atTop_atBot.1 hbot) left with ⟨M, hM⟩
    refine ⟨max M 1, ?_⟩
    constructor
    · exact lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_right M 1)
    · exact hM (max M 1) (Nat.le_max_left M 1)
  let n : ℕ := Nat.find hS_nonempty
  have hn_spec : 0 < n ∧ Y n ≤ left := Nat.find_spec hS_nonempty
  have hn_pos : 0 < n := hn_spec.1
  have hn_le : Y n ≤ left := hn_spec.2
  have hprev_gt : left < Y (n - 1) := by
    by_cases h_one : n = 1
    · have hleft_lt_zero : left < 0 := by
        simp [left]
        omega
      simpa [h_one, left, hstart] using hleft_lt_zero
    · have hpred_pos : 0 < n - 1 := by omega
      have hpred_not_le : ¬ Y (n - 1) ≤ left := by
        intro hpred_le
        have hmin : n ≤ n - 1 := Nat.find_min' hS_nonempty ⟨hpred_pos, hpred_le⟩
        omega
      exact lt_of_not_ge hpred_not_le
  have hpred_succ : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hn_pos)
  rcases hstep (n - 1) with hright | hleft
  · rw [hpred_succ] at hright
    have : left < Y n := by omega
    exact False.elim (not_lt_of_ge hn_le this)
  · rw [hpred_succ] at hleft
    have hn_eq : Y n = left := by omega
    refine ⟨n, by simpa [left] using hn_eq, ?_⟩
    intro m hm
    have hm_ne_left : Y m ≠ left := by
      intro hm_left
      by_cases hm_zero : m = 0
      · have hleft_ne_zero : left ≠ 0 := by
          simp [left]
          omega
        exact hleft_ne_zero <| hm_left.symm.trans (by simpa [hm_zero] using hstart)
      · have hm_pos : 0 < m := Nat.pos_iff_ne_zero.mpr hm_zero
        have hmin : n ≤ m := Nat.find_min' hS_nonempty ⟨hm_pos, by simpa [hm_left]⟩
        exact (not_le_of_gt hm) hmin
    have hm_ne_right : Y m ≠ ((N + 1 : ℕ) : ℤ) := by
      intro hm_right
      have := hbounded m
      omega
    intro hm_mem
    simp [left] at hm_mem
    rcases hm_mem with hm_left | hm_right
    · exact hm_ne_left <| by simpa [left] using hm_left
    · exact hm_ne_right hm_right

/-- If a nearest-neighbor integer path started at `0` stays strictly
above `-(N + 1)` and tends to `+∞`, then its first exit from the symmetric corridor
`[-(N + 1), N + 1]` occurs at the right boundary. -/
private theorem integerPath_hitsRightBoundary_before_left_of_bddBelow_and_tendsto_atTop
    (Y : ℕ → ℤ) (N : ℕ) (hstart : Y 0 = 0)
    (hstep : ∀ n : ℕ, Y (n + 1) = Y n + 1 ∨ Y (n + 1) = Y n - 1)
    (hbounded : ∀ n : ℕ, -((N + 1 : ℕ) : ℤ) < Y n)
    (htop : Tendsto Y atTop atTop) :
    ∃ n : ℕ, Y n = ((N + 1 : ℕ) : ℤ) ∧
      ∀ m < n, Y m ∉ ({-((N + 1 : ℕ) : ℤ), ((N + 1 : ℕ) : ℤ)} : Set ℤ) := by
  let Z : ℕ → ℤ := fun n ↦ -Y n
  have hZstart : Z 0 = 0 := by simpa [Z, hstart]
  have hZstep : ∀ n : ℕ, Z (n + 1) = Z n + 1 ∨ Z (n + 1) = Z n - 1 := by
    intro n
    rcases hstep n with hright | hleft
    · right
      simp [Z]
      omega
    · left
      simp [Z]
      omega
  have hZbounded : ∀ n : ℕ, Z n < ((N + 1 : ℕ) : ℤ) := by
    intro n
    have h := hbounded n
    simp [Z] at *
    omega
  have hZbot : Tendsto Z atTop atBot :=
    tendsto_neg_atTop_atBot.comp htop
  rcases integerPath_hitsLeftBoundary_before_right_of_bddAbove_and_tendsto_atBot
      (Y := Z) (N := N) hZstart hZstep hZbounded hZbot with ⟨n, hn, havoid⟩
  refine ⟨n, ?_, ?_⟩
  · simp [Z] at hn
    omega
  · intro m hm
    have hm' := havoid m hm
    intro hm_mem
    apply hm'
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, Z] at hm_mem ⊢
    rcases hm_mem with hm_left | hm_right
    · right
      omega
    · left
      omega

/-- The deterministic corridor witness above packages directly into the
first-hit event at the left wall. -/
private theorem integerPath_leftBoundaryHitEvent_of_bddAbove_and_tendsto_atBot
    {Ω' : Type*} [MeasurableSpace Ω']
    (u : ℕ → Ω' → ℤ) (N : ℕ) {ω : Ω'}
    (hstart : u 0 ω = 0)
    (hstep : ∀ n : ℕ, u (n + 1) ω = u n ω + 1 ∨ u (n + 1) ω = u n ω - 1)
    (hbounded : ∀ n : ℕ, u n ω < ((N + 1 : ℕ) : ℤ))
    (hbot : Tendsto (fun n ↦ u n ω) atTop atBot) :
    hittingAfter u ({-((N + 1 : ℕ) : ℤ), ((N + 1 : ℕ) : ℤ)} : Set ℤ) 0 ω < ⊤ ∧
      stoppedValue u (hittingAfter u ({-((N + 1 : ℕ) : ℤ), ((N + 1 : ℕ) : ℤ)} : Set ℤ) 0) ω =
        -((N + 1 : ℕ) : ℤ) := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  rcases integerPath_hitsLeftBoundary_before_right_of_bddAbove_and_tendsto_atBot
      (Y := fun n ↦ u n ω) (N := N) hstart hstep hbounded hbot with ⟨n, hn, havoid⟩
  have hfirst :
      ∃ n : ℕ, u n ω = left ∧ ∀ m < n, u m ω ∉ insert left ({right} : Set ℤ) := by
    refine ⟨n, by simpa [left] using hn, ?_⟩
    intro m hm
    simpa [left, right, or_comm, or_left_comm] using havoid m hm
  -- Proof comment: the earliest left-wall witness is exactly the owner-side first-hit event.
  simpa [left, right, or_comm, or_left_comm] using
    (firstHitEvent_iff_exists u ({right} : Set ℤ) left ω).2 hfirst

/-- The positive-direction corridor witness packages into the
corresponding first-hit event at the right wall. -/
private theorem integerPath_rightBoundaryHitEvent_of_bddBelow_and_tendsto_atTop
    {Ω' : Type*} [MeasurableSpace Ω']
    (u : ℕ → Ω' → ℤ) (N : ℕ) {ω : Ω'}
    (hstart : u 0 ω = 0)
    (hstep : ∀ n : ℕ, u (n + 1) ω = u n ω + 1 ∨ u (n + 1) ω = u n ω - 1)
    (hbounded : ∀ n : ℕ, -((N + 1 : ℕ) : ℤ) < u n ω)
    (htop : Tendsto (fun n ↦ u n ω) atTop atTop) :
    hittingAfter u ({-((N + 1 : ℕ) : ℤ), ((N + 1 : ℕ) : ℤ)} : Set ℤ) 0 ω < ⊤ ∧
      stoppedValue u (hittingAfter u ({-((N + 1 : ℕ) : ℤ), ((N + 1 : ℕ) : ℤ)} : Set ℤ) 0) ω =
        ((N + 1 : ℕ) : ℤ) := by
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  rcases integerPath_hitsRightBoundary_before_left_of_bddBelow_and_tendsto_atTop
      (Y := fun n ↦ u n ω) (N := N) hstart hstep hbounded htop with ⟨n, hn, havoid⟩
  have hfirst :
      ∃ n : ℕ, u n ω = right ∧ ∀ m < n, u m ω ∉ insert right ({left} : Set ℤ) := by
    refine ⟨n, by simpa [right] using hn, ?_⟩
    intro m hm
    simpa [left, right, or_comm, or_left_comm] using havoid m hm
  -- Proof comment: the reflected corridor witness is exactly the right-wall first-hit event.
  have hmain :
      hittingAfter u ({right, left} : Set ℤ) 0 ω < ⊤ ∧
        stoppedValue u (hittingAfter u ({right, left} : Set ℤ) 0) ω = right := by
    simpa [left, right, or_comm, or_left_comm] using
      (firstHitEvent_iff_exists u ({left} : Set ℤ) right ω).2 hfirst
  have hpair : ({right, left} : Set ℤ) = ({left, right} : Set ℤ) := by
    ext z
    simp [or_comm]
  rw [hpair] at hmain
  exact hmain

/-- The event `Xₙ → -∞` is the union of its fixed upper-bound slices. -/
private theorem tendstoAtBot_set_eq_iUnion_uniformUpperSlices
    (X : ℕ → Ω → ℤ) :
    {ω | Tendsto (fun n ↦ X n ω) atTop atBot} =
      ⋃ N : ℕ, {ω | Tendsto (fun n ↦ X n ω) atTop atBot ∧
        ∀ n : ℕ, X n ω < ((N + 1 : ℕ) : ℤ)} := by
  ext ω
  constructor
  · intro hω
    rcases integerPath_bddAbove_of_tendsto_atBot (Y := fun n ↦ X n ω) hω with ⟨M, hM⟩
    rcases exists_nat_gt M with ⟨N, hN⟩
    refine Set.mem_iUnion.2 ⟨N, ?_⟩
    constructor
    · exact hω
    · intro n
      have hN' : M < ((N + 1 : ℕ) : ℤ) := by
        have hsucc : (N : ℤ) < ((N + 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.lt_succ_self N
        exact lt_trans hN hsucc
      exact lt_trans (hM n) hN'
  · intro hω
    rcases Set.mem_iUnion.1 hω with ⟨N, hN⟩
    exact hN.1

/-- The event `Xₙ → +∞` is the union of its fixed lower-bound slices.
This is the positive-direction companion to the upper-slice decomposition above. -/
private theorem tendstoAtTop_set_eq_iUnion_uniformLowerSlices
    (X : ℕ → Ω → ℤ) :
    {ω | Tendsto (fun n ↦ X n ω) atTop atTop} =
      ⋃ N : ℕ, {ω | Tendsto (fun n ↦ X n ω) atTop atTop ∧
        ∀ n : ℕ, -((N + 1 : ℕ) : ℤ) < X n ω} := by
  ext ω
  constructor
  · intro hω
    rcases integerPath_bddBelow_of_tendsto_atTop (Y := fun n ↦ X n ω) hω with ⟨M, hM⟩
    rcases exists_nat_gt (-M) with ⟨N, hN⟩
    refine Set.mem_iUnion.2 ⟨N, ?_⟩
    constructor
    · exact hω
    · intro n
      have hN' : -((N + 1 : ℕ) : ℤ) < M := by
        have hN'' : (-M : ℤ) < ((N + 1 : ℕ) : ℤ) := by
          have hsucc : (N : ℤ) < ((N + 1 : ℕ) : ℤ) := by
            exact_mod_cast Nat.lt_succ_self N
          exact lt_trans hN hsucc
        omega
      exact lt_trans hN' (hM n)
  · intro hω
    rcases Set.mem_iUnion.1 hω with ⟨N, hN⟩
    exact hN.1

/-- Each fixed upper-bound slice of the `-∞` event is dominated by the
left exit probability from the symmetric corridor `[-(N + 1), N + 1]`. -/
private theorem tendstoAtBot_uniformUpperSlice_real_le_leftBoundaryF_A
    (W : RandomEnvironment) (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (N : ℕ) :
    ((P 0 : Measure Ω)
      {ω | Tendsto (fun n ↦ X n ω) atTop atBot ∧
          ∀ n : ℕ, X n ω < ((N + 1 : ℕ) : ℤ)}).toReal ≤
      F_A P X ({((N + 1 : ℕ) : ℤ)} : Set ℤ) 0 (-((N + 1 : ℕ) : ℤ)) := by
  let μ : Measure Ω := (P 0 : Measure Ω)
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let E : Set Ω := {ω | Tendsto (fun n ↦ X n ω) atTop atBot ∧
    ∀ n : ℕ, X n ω < right}
  let B : Set Ω := {ω | hittingAfter X ({right, left} : Set ℤ) 1 ω < ⊤ ∧
    stoppedValue X (hittingAfter X ({right, left} : Set ℤ) 1) ω = left}
  have hsubset : E ≤ᵐ[μ] B := by
    filter_upwards [initialState_ae_eq_start_local (p := randomEnvironmentTransitionMatrix W)
      (P := P) (X := X) 0, randomEnvironmentWalk_ae_nearestNeighbor (P := P) (X := X) W 0] with
      ω hstart hstep
    intro hω
    have hboundary0 :
        hittingAfter X ({left, right} : Set ℤ) 0 ω < ⊤ ∧
          stoppedValue X (hittingAfter X ({left, right} : Set ℤ) 0) ω = left :=
      integerPath_leftBoundaryHitEvent_of_bddAbove_and_tendsto_atBot
        (u := X) (N := N) hstart hstep hω.2 hω.1
    have hboundary0' :
        hittingAfter X ({right, left} : Set ℤ) 0 ω < ⊤ ∧
          stoppedValue X (hittingAfter X ({right, left} : Set ℤ) 0) ω = left := by
      have hpair : ({right, left} : Set ℤ) = ({left, right} : Set ℤ) := by
        ext z
        simp [or_comm]
      rw [hpair]
      exact hboundary0
    have h0_not_mem : X 0 ω ∉ ({right, left} : Set ℤ) := by
      simp [hstart, left, right]
      omega
    have hτ :
        hittingAfter X ({right, left} : Set ℤ) 0 ω =
          hittingAfter X ({right, left} : Set ℤ) 1 ω :=
      hittingAfter_zero_eq_one_of_not_mem_initial_local (X := X) (A := ({right, left} : Set ℤ))
        h0_not_mem
    have hstop :
        stoppedValue X (hittingAfter X ({right, left} : Set ℤ) 0) ω =
          stoppedValue X (hittingAfter X ({right, left} : Set ℤ) 1) ω := by
      simp [stoppedValue, hτ]
    -- Proof comment: once the path stays below the right wall and tends to `-∞`, the deterministic
    -- corridor lemma forces a left-wall hit before any right-wall hit.
    refine ⟨?_, ?_⟩
    · simpa [B, hτ] using hboundary0'.1
    · rw [← hstop]
      exact hboundary0'.2
  have hμ_le : μ E ≤ μ B := measure_mono_ae hsubset
  have hreal_le : (μ E).toReal ≤ (μ B).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ B) hμ_le
  have hx0 : (0 : ℤ) ∉ ({right, left} : Set ℤ) := by
    simp [left, right]
    omega
  calc
    ((P 0 : Measure Ω) {ω | Tendsto (fun n ↦ X n ω) atTop atBot ∧
        ∀ n : ℕ, X n ω < ((N + 1 : ℕ) : ℤ)}).toReal
        = (μ E).toReal := by rfl
    _ ≤ (μ B).toReal := hreal_le
    _ = F_A P X ({right} : Set ℤ) 0 left := by
          simpa [μ, B, left, right] using
            boundaryHitDistribution_eq_F_A_of_not_mem_boundary
              (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
              (a := right) (b := left) (x := 0) hx0

/-- Each fixed lower-bound slice of the `+∞` event is dominated by the
right exit probability from the symmetric corridor `[-(N + 1), N + 1]`. -/
private theorem tendstoAtTop_uniformLowerSlice_real_le_rightBoundaryF_A
    (W : RandomEnvironment) (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (N : ℕ) :
    ((P 0 : Measure Ω)
      {ω | Tendsto (fun n ↦ X n ω) atTop atTop ∧
          ∀ n : ℕ, -((N + 1 : ℕ) : ℤ) < X n ω}).toReal ≤
      F_A P X ({-((N + 1 : ℕ) : ℤ)} : Set ℤ) 0 (((N + 1 : ℕ) : ℤ)) := by
  let μ : Measure Ω := (P 0 : Measure Ω)
  let left : ℤ := -((N + 1 : ℕ) : ℤ)
  let right : ℤ := ((N + 1 : ℕ) : ℤ)
  let E : Set Ω := {ω | Tendsto (fun n ↦ X n ω) atTop atTop ∧
    ∀ n : ℕ, left < X n ω}
  let B : Set Ω := {ω | hittingAfter X ({left, right} : Set ℤ) 1 ω < ⊤ ∧
    stoppedValue X (hittingAfter X ({left, right} : Set ℤ) 1) ω = right}
  have hsubset : E ≤ᵐ[μ] B := by
    filter_upwards [initialState_ae_eq_start_local (p := randomEnvironmentTransitionMatrix W)
      (P := P) (X := X) 0, randomEnvironmentWalk_ae_nearestNeighbor (P := P) (X := X) W 0] with
      ω hstart hstep
    intro hω
    have hboundary0 :
        hittingAfter X ({left, right} : Set ℤ) 0 ω < ⊤ ∧
          stoppedValue X (hittingAfter X ({left, right} : Set ℤ) 0) ω = right :=
      integerPath_rightBoundaryHitEvent_of_bddBelow_and_tendsto_atTop
        (u := X) (N := N) hstart hstep hω.2 hω.1
    have h0_not_mem : X 0 ω ∉ ({left, right} : Set ℤ) := by
      simp [hstart, left, right]
      omega
    have hτ :
        hittingAfter X ({left, right} : Set ℤ) 0 ω =
          hittingAfter X ({left, right} : Set ℤ) 1 ω :=
      hittingAfter_zero_eq_one_of_not_mem_initial_local (X := X) (A := ({left, right} : Set ℤ))
        h0_not_mem
    have hstop :
        stoppedValue X (hittingAfter X ({left, right} : Set ℤ) 0) ω =
          stoppedValue X (hittingAfter X ({left, right} : Set ℤ) 1) ω := by
      simp [stoppedValue, hτ]
    -- Proof comment: the positive-direction slice forces the first corridor exit to occur at the
    -- right wall before the path can ever hit the left wall.
    refine ⟨?_, ?_⟩
    · simpa [B, hτ] using hboundary0.1
    · rw [← hstop]
      exact hboundary0.2
  have hμ_le : μ E ≤ μ B := measure_mono_ae hsubset
  have hreal_le : (μ E).toReal ≤ (μ B).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ B) hμ_le
  have hx0 : (0 : ℤ) ∉ ({left, right} : Set ℤ) := by
    simp [left, right]
    omega
  calc
    ((P 0 : Measure Ω) {ω | Tendsto (fun n ↦ X n ω) atTop atTop ∧
        ∀ n : ℕ, -((N + 1 : ℕ) : ℤ) < X n ω}).toReal
        = (μ E).toReal := by rfl
    _ ≤ (μ B).toReal := hreal_le
    _ = F_A P X ({left} : Set ℤ) 0 right := by
          simpa [μ, B, left, right] using
            boundaryHitDistribution_eq_F_A_of_not_mem_boundary
              (P := P) (X := X) (p := randomEnvironmentTransitionMatrix W)
              (a := left) (b := right) (x := 0) hx0

/-- Every finite left Solomon prefix sum stays finite in an elliptic
environment because each summand is finite. -/
private theorem randomEnvironmentLeftPrefixSum_ne_top
    (hW : W.IsElliptic) (N : ℕ) :
    randomEnvironmentLeftPrefixSum W N ≠ ∞ := by
  -- Proof comment: a finite `ENNReal` sum is finite once each term is finite.
  exact ENNReal.sum_ne_top.2 fun i hi ↦
    randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW i

/-- Every finite right Solomon prefix sum stays finite in an elliptic
environment because each summand is finite. -/
private theorem randomEnvironmentRightPrefixSum_ne_top
    (hW : W.IsElliptic) (N : ℕ) :
    randomEnvironmentRightPrefixSum W N ≠ ∞ := by
  -- Proof comment: finiteness of the right-series terms propagates to every finite prefix sum.
  exact ENNReal.sum_ne_top.2 fun i hi ↦
    randomEnvironmentRightSeriesTerm_ne_top (W := W) hW i

/-- The left Solomon prefix sum is strictly positive because the zeroth
term is the positive empty product `1`. -/
private theorem randomEnvironmentLeftPrefixSum_pos
    (hW : W.IsElliptic) (N : ℕ) :
    0 < randomEnvironmentLeftPrefixSum W N := by
  have hterm0 :
      0 < randomEnvironmentLeftSeriesTerm W 0 := by
    exact randomEnvironmentLeftSeriesTerm_pos (W := W) hW 0
  have hzero_mem : 0 ∈ Finset.range (N + 1) := by
    simp
  -- Proof comment: the positive zeroth term appears in every corridor prefix.
  exact lt_of_lt_of_le hterm0 <|
    Finset.single_le_sum (fun i hi ↦ by exact zero_le) hzero_mem

/-- The right Solomon prefix sum is strictly positive because the zeroth
term is the positive ratio `ρ[W](0)`. -/
private theorem randomEnvironmentRightPrefixSum_pos
    (hW : W.IsElliptic) (N : ℕ) :
    0 < randomEnvironmentRightPrefixSum W N := by
  have hterm0 :
      0 < randomEnvironmentRightSeriesTerm W 0 := by
    exact randomEnvironmentRightSeriesTerm_pos (W := W) hW 0
  have hzero_mem : 0 ∈ Finset.range (N + 1) := by
    simp
  -- Proof comment: every shifted right prefix includes the positive first Solomon factor.
  exact lt_of_lt_of_le hterm0 <|
    Finset.single_le_sum (fun i hi ↦ by exact zero_le) hzero_mem

/-- The shifted finite left Solomon prefixes converge to the full left
series `R_w^-`. -/
private theorem randomEnvironmentLeftPrefixSum_tendsto
    (W : RandomEnvironment) :
    Tendsto (fun N : ℕ ↦ randomEnvironmentLeftPrefixSum W N) atTop (nhds R⁻[W]) := by
  -- Proof comment: `randomEnvironmentLeftPrefixSum W N` is exactly the `(N + 1)`st partial sum
  -- of the defining `tsum` for `R_w^-`.
  simpa [randomEnvironmentLeftSeries_def, randomEnvironmentLeftPrefixSum] using!
    (ENNReal.tendsto_nat_tsum (randomEnvironmentLeftSeriesTerm W)).comp
      (tendsto_add_atTop_nat 1)

/-- The shifted finite right Solomon prefixes converge to the full right
series `R_w^+`. -/
private theorem randomEnvironmentRightPrefixSum_tendsto
    (W : RandomEnvironment) :
    Tendsto (fun N : ℕ ↦ randomEnvironmentRightPrefixSum W N) atTop (nhds R⁺[W]) := by
  -- Proof comment: the right prefix owner is the same shifted partial-sum surface for `R_w^+`.
  simpa [randomEnvironmentRightSeries_def, randomEnvironmentRightPrefixSum] using!
    (ENNReal.tendsto_nat_tsum (randomEnvironmentRightSeriesTerm W)).comp
      (tendsto_add_atTop_nat 1)

/-- Finite `ℝ≥0∞` values that diverge to `∞` have real parts that
diverge to `+∞`. -/
private theorem ennrealToReal_tendsto_atTop_of_tendsto_top
    {f : ℕ → ℝ≥0∞} (hfinite : ∀ n : ℕ, f n ≠ ∞)
    (htop : Tendsto f atTop (nhds ∞)) :
    Tendsto (fun n : ℕ ↦ (f n).toReal) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro r
  have hEventually : ∀ᶠ n : ℕ in atTop, ((⌈r⌉₊ : ℕ) : ℝ≥0∞) < f n :=
    (ENNReal.tendsto_nhds_top_iff_nat.1 htop) ⌈r⌉₊
  filter_upwards [hEventually] with n hn
  have hceil_le : r ≤ (⌈r⌉₊ : ℝ) := by
    exact Nat.le_ceil r
  have htoReal_ge : (⌈r⌉₊ : ℝ) ≤ (f n).toReal := by
    simpa using ENNReal.toReal_mono (hfinite n) (le_of_lt hn)
  exact le_trans hceil_le htoReal_ge

/-- When both Solomon series are finite, the finite symmetric-corridor
prefix ratios converge to the limiting Solomon ratio. -/
private theorem twoRayPrefixRatio_tendsto_of_bothFinite
    (hW : W.IsElliptic) (hleft : R⁻[W] < ∞) (hright : R⁺[W] < ∞) :
    Tendsto (fun N : ℕ ↦ randomEnvironmentLeftExitPrefixRatio W N) atTop
      (nhds (R⁺[W].toReal / (R⁻[W].toReal + R⁺[W].toReal))) := by
  have hleftReal :
      Tendsto (fun N : ℕ ↦ (randomEnvironmentLeftPrefixSum W N).toReal) atTop
        (nhds R⁻[W].toReal) := by
    -- Proof comment: finite left prefixes converge in `ℝ≥0∞`, so continuity of `toReal` at the
    -- finite limit transports that convergence to `ℝ`.
    exact (ENNReal.tendsto_toReal hleft.ne).comp
      (randomEnvironmentLeftPrefixSum_tendsto (W := W))
  have hrightReal :
      Tendsto (fun N : ℕ ↦ (randomEnvironmentRightPrefixSum W N).toReal) atTop
        (nhds R⁺[W].toReal) := by
    -- Proof comment: the same continuity argument applies to the right prefix sums.
    exact (ENNReal.tendsto_toReal hright.ne).comp
      (randomEnvironmentRightPrefixSum_tendsto (W := W))
  have hleft_pos : 0 < R⁻[W].toReal := by
    exact ENNReal.toReal_pos ((randomEnvironmentLeftSeries_pos (W := W)).ne') hleft.ne
  have hright_pos : 0 < R⁺[W].toReal := by
    exact ENNReal.toReal_pos ((randomEnvironmentRightSeries_pos (W := W) hW).ne') hright.ne
  have hsum_ne : R⁻[W].toReal + R⁺[W].toReal ≠ 0 := by
    exact (add_pos hleft_pos hright_pos).ne'
  have hden :
      Tendsto
        (fun N : ℕ ↦
          (randomEnvironmentLeftPrefixSum W N).toReal +
            (randomEnvironmentRightPrefixSum W N).toReal)
        atTop
        (nhds (R⁻[W].toReal + R⁺[W].toReal)) :=
    hleftReal.add hrightReal
  -- Proof comment: once both finite prefix sums converge, the ratio owner is a continuous real
  -- quotient because the limiting total resistance is strictly positive.
  simpa [randomEnvironmentLeftExitPrefixRatio] using!
    hrightReal.div hden hsum_ne

/-- The finite left/right corridor exit ratios are complementary,
because both use the same total prefix resistance in the denominator. -/
private theorem randomEnvironmentRightExitPrefixRatio_eq_one_sub_leftExitPrefixRatio
    (hW : W.IsElliptic) (N : ℕ) :
    randomEnvironmentRightExitPrefixRatio W N =
      1 - randomEnvironmentLeftExitPrefixRatio W N := by
  let leftSum : ℝ≥0∞ := randomEnvironmentLeftPrefixSum W N
  let rightSum : ℝ≥0∞ := randomEnvironmentRightPrefixSum W N
  have hleftSum_pos : 0 < leftSum.toReal := by
    have hterm0 : 0 < (randomEnvironmentLeftSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        ((randomEnvironmentLeftSeriesTerm_pos (W := W) hW 0).ne')
        (randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentLeftSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentLeftSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentLeftSeriesTerm_ne_top (W := W) hW i
  have hrightSum_pos : 0 < rightSum.toReal := by
    have hterm0 : 0 < (randomEnvironmentRightSeriesTerm W 0).toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentRightSeriesTerm_pos (W := W) hW 0).ne'
        (randomEnvironmentRightSeriesTerm_ne_top (W := W) hW 0)
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hsum_pos :
        0 < Finset.sum (Finset.range (N + 1))
          (fun i ↦ (randomEnvironmentRightSeriesTerm W i).toReal) := by
      exact lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg) hmem)
    change 0 <
      (Finset.sum (Finset.range (N + 1))
        (fun i ↦ randomEnvironmentRightSeriesTerm W i)).toReal
    rw [ENNReal.toReal_sum]
    · exact hsum_pos
    · intro i hi
      exact randomEnvironmentRightSeriesTerm_ne_top (W := W) hW i
  have hsum_ne : leftSum.toReal + rightSum.toReal ≠ 0 := (add_pos hleftSum_pos hrightSum_pos).ne'
  -- Proof comment: the two finite exit ratios add to `1` because they share the same positive
  -- denominator and their numerators sum to the full prefix resistance.
  rw [eq_sub_iff_add_eq, randomEnvironmentRightExitPrefixRatio, randomEnvironmentLeftExitPrefixRatio]
  calc
    leftSum.toReal / (leftSum.toReal + rightSum.toReal) +
        rightSum.toReal / (leftSum.toReal + rightSum.toReal)
        = (leftSum.toReal + rightSum.toReal) / (leftSum.toReal + rightSum.toReal) := by
            rw [add_div]
    _ = 1 := by rw [div_self hsum_ne]

/-- When both Solomon series are finite, the complementary finite
symmetric-corridor prefix ratios converge to the left Solomon ratio. -/
private theorem leftPrefixRatio_tendsto_of_bothFinite
    (hW : W.IsElliptic) (hleft : R⁻[W] < ∞) (hright : R⁺[W] < ∞) :
    Tendsto (fun N : ℕ ↦ randomEnvironmentRightExitPrefixRatio W N) atTop
      (nhds (R⁻[W].toReal / (R⁻[W].toReal + R⁺[W].toReal))) := by
  have hratio :
      (fun N : ℕ ↦ randomEnvironmentRightExitPrefixRatio W N) =
        fun N ↦ 1 - randomEnvironmentLeftExitPrefixRatio W N := by
    funext N
    exact randomEnvironmentRightExitPrefixRatio_eq_one_sub_leftExitPrefixRatio
      (W := W) hW N
  let leftSeries : ℝ≥0∞ := R⁻[W]
  let rightSeries : ℝ≥0∞ := R⁺[W]
  have hleft_pos : 0 < leftSeries.toReal := by
    exact ENNReal.toReal_pos ((randomEnvironmentLeftSeries_pos (W := W)).ne') hleft.ne
  have hright_pos : 0 < rightSeries.toReal := by
    exact ENNReal.toReal_pos ((randomEnvironmentRightSeries_pos (W := W) hW).ne') hright.ne
  have hsum_ne : leftSeries.toReal + rightSeries.toReal ≠ 0 := (add_pos hleft_pos hright_pos).ne'
  have htarget :
      1 - (rightSeries.toReal / (leftSeries.toReal + rightSeries.toReal)) =
        leftSeries.toReal / (leftSeries.toReal + rightSeries.toReal) := by
    apply (sub_eq_iff_eq_add).2
    calc
      1 = (leftSeries.toReal + rightSeries.toReal) / (leftSeries.toReal + rightSeries.toReal) := by
            rw [div_self hsum_ne]
      _ = leftSeries.toReal / (leftSeries.toReal + rightSeries.toReal) +
            rightSeries.toReal / (leftSeries.toReal + rightSeries.toReal) := by
              rw [add_div]
  rw [hratio]
  -- Proof comment: the right-exit ratios are the complements of the left-exit ratios, so the
  -- limit follows from the left-ratio theorem by subtracting from the constant sequence `1`.
  have hconst :
      Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds (1 : ℝ)) := tendsto_const_nhds
  have hsub :
      Tendsto (fun N : ℕ ↦ 1 - randomEnvironmentLeftExitPrefixRatio W N) atTop
        (nhds (1 - rightSeries.toReal / (leftSeries.toReal + rightSeries.toReal))) :=
    hconst.sub (twoRayPrefixRatio_tendsto_of_bothFinite (W := W) hW hleft hright)
  have htarget_nhds :
      nhds (1 - rightSeries.toReal / (leftSeries.toReal + rightSeries.toReal)) =
        nhds (leftSeries.toReal / (leftSeries.toReal + rightSeries.toReal)) := by
    rw [htarget]
  simpa [leftSeries, rightSeries] using (htarget_nhds ▸ hsub)

/-- If the left Solomon series diverges while the right one is finite,
then the finite right-prefix ratios tend to `0`. -/
private theorem rightPrefixRatio_tendsto_zero_of_leftSeries_eq_top
    (hW : W.IsElliptic) (hright : R⁺[W] < ∞) (hleft : R⁻[W] = ∞) :
    Tendsto (fun N : ℕ ↦ randomEnvironmentLeftExitPrefixRatio W N) atTop (nhds (0 : ℝ)) := by
  have hleftPrefixTop :
      Tendsto (fun N : ℕ ↦ randomEnvironmentLeftPrefixSum W N) atTop (nhds ∞) := by
    have hbase := randomEnvironmentLeftPrefixSum_tendsto (W := W)
    have hseries : R⁻[W] = ∞ := hleft
    rw [show R⁻[W] = ∞ by exact hseries] at hbase
    exact hbase
  have hleftToRealTop :
      Tendsto (fun N : ℕ ↦ (randomEnvironmentLeftPrefixSum W N).toReal) atTop atTop := by
    -- Proof comment: divergent finite left prefixes force their real parts to diverge.
    exact ennrealToReal_tendsto_atTop_of_tendsto_top
      (fun N ↦ randomEnvironmentLeftPrefixSum_ne_top (W := W) hW N)
      hleftPrefixTop
  have hInv :
      Tendsto (fun N : ℕ ↦ (randomEnvironmentLeftPrefixSum W N).toReal⁻¹) atTop (nhds 0) :=
    hleftToRealTop.inv_tendsto_atTop
  have hUpper :
      Tendsto
        (fun N : ℕ ↦ R⁺[W].toReal * (randomEnvironmentLeftPrefixSum W N).toReal⁻¹)
        atTop
        (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hInv)
  apply squeeze_zero
  · intro N
    unfold randomEnvironmentLeftExitPrefixRatio
    positivity
  · intro N
    let leftSum : ℝ≥0∞ := randomEnvironmentLeftPrefixSum W N
    let rightSum : ℝ≥0∞ := randomEnvironmentRightPrefixSum W N
    have hleftPos : 0 < leftSum.toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentLeftPrefixSum_pos (W := W) hW N).ne'
        (randomEnvironmentLeftPrefixSum_ne_top (W := W) hW N)
    have hrightLe : rightSum ≤ R⁺[W] := by
      rw [randomEnvironment_rightSeries_eq_iSup_prefixSucc]
      exact le_iSup (fun n : ℕ ↦ randomEnvironmentRightPrefixSum W n) N
    have hrightRealLe : rightSum.toReal ≤ R⁺[W].toReal := by
      exact ENNReal.toReal_mono hright.ne hrightLe
    have hleftLeDenom : leftSum.toReal ≤ leftSum.toReal + rightSum.toReal := by
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    have hInvLe :
        (leftSum.toReal + rightSum.toReal)⁻¹ ≤ (leftSum.toReal)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hleftPos hleftLeDenom
    calc
      randomEnvironmentLeftExitPrefixRatio W N
          = rightSum.toReal / (leftSum.toReal + rightSum.toReal) := by
              simp [randomEnvironmentLeftExitPrefixRatio, leftSum, rightSum]
      _ = rightSum.toReal * (leftSum.toReal + rightSum.toReal)⁻¹ := by
            rw [div_eq_mul_inv]
      _ ≤ rightSum.toReal * (leftSum.toReal)⁻¹ := by
            exact mul_le_mul_of_nonneg_left hInvLe ENNReal.toReal_nonneg
      _ ≤ R⁺[W].toReal * (leftSum.toReal)⁻¹ := by
            exact mul_le_mul_of_nonneg_right hrightRealLe
              (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = R⁺[W].toReal * (randomEnvironmentLeftPrefixSum W N).toReal⁻¹ := by
            simp [leftSum]
  · simpa using hUpper

/-- If the right Solomon series diverges while the left one is finite,
then the finite left-prefix ratios tend to `0`. -/
private theorem leftPrefixRatio_tendsto_zero_of_rightSeries_eq_top
    (hW : W.IsElliptic) (hleft : R⁻[W] < ∞) (hright : R⁺[W] = ∞) :
    Tendsto (fun N : ℕ ↦ randomEnvironmentRightExitPrefixRatio W N) atTop (nhds (0 : ℝ)) := by
  have hrightPrefixTop :
      Tendsto (fun N : ℕ ↦ randomEnvironmentRightPrefixSum W N) atTop (nhds ∞) := by
    have hbase := randomEnvironmentRightPrefixSum_tendsto (W := W)
    have hseries : R⁺[W] = ∞ := hright
    rw [show R⁺[W] = ∞ by exact hseries] at hbase
    exact hbase
  have hrightToRealTop :
      Tendsto (fun N : ℕ ↦ (randomEnvironmentRightPrefixSum W N).toReal) atTop atTop := by
    -- Proof comment: divergent finite right prefixes force their real parts to diverge.
    exact ennrealToReal_tendsto_atTop_of_tendsto_top
      (fun N ↦ randomEnvironmentRightPrefixSum_ne_top (W := W) hW N)
      hrightPrefixTop
  have hInv :
      Tendsto (fun N : ℕ ↦ (randomEnvironmentRightPrefixSum W N).toReal⁻¹) atTop (nhds 0) :=
    hrightToRealTop.inv_tendsto_atTop
  have hUpper :
      Tendsto
        (fun N : ℕ ↦ R⁻[W].toReal * (randomEnvironmentRightPrefixSum W N).toReal⁻¹)
        atTop
        (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hInv)
  apply squeeze_zero
  · intro N
    unfold randomEnvironmentRightExitPrefixRatio
    positivity
  · intro N
    let leftSum : ℝ≥0∞ := randomEnvironmentLeftPrefixSum W N
    let rightSum : ℝ≥0∞ := randomEnvironmentRightPrefixSum W N
    have hrightPos : 0 < rightSum.toReal := by
      exact ENNReal.toReal_pos
        (randomEnvironmentRightPrefixSum_pos (W := W) hW N).ne'
        (randomEnvironmentRightPrefixSum_ne_top (W := W) hW N)
    have hleftLe : leftSum ≤ R⁻[W] := by
      rw [randomEnvironment_leftSeries_eq_iSup_prefixSucc]
      exact le_iSup (fun n : ℕ ↦ randomEnvironmentLeftPrefixSum W n) N
    have hleftRealLe : leftSum.toReal ≤ R⁻[W].toReal := by
      exact ENNReal.toReal_mono hleft.ne hleftLe
    have hrightLeDenom : rightSum.toReal ≤ leftSum.toReal + rightSum.toReal := by
      exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    have hInvLe :
        (leftSum.toReal + rightSum.toReal)⁻¹ ≤ (rightSum.toReal)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hrightPos hrightLeDenom
    calc
      randomEnvironmentRightExitPrefixRatio W N
          = leftSum.toReal / (leftSum.toReal + rightSum.toReal) := by
              simp [randomEnvironmentRightExitPrefixRatio, leftSum, rightSum]
      _ = leftSum.toReal * (leftSum.toReal + rightSum.toReal)⁻¹ := by
            rw [div_eq_mul_inv]
      _ ≤ leftSum.toReal * (rightSum.toReal)⁻¹ := by
            exact mul_le_mul_of_nonneg_left hInvLe ENNReal.toReal_nonneg
      _ ≤ R⁻[W].toReal * (rightSum.toReal)⁻¹ := by
            exact mul_le_mul_of_nonneg_right hleftRealLe
              (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = R⁻[W].toReal * (randomEnvironmentRightPrefixSum W N).toReal⁻¹ := by
            simp [rightSum]
  · simpa using hUpper

/-- For an elliptic environment, if `R_w^- < ∞` or `R_w^+ < ∞`, then the
probability that the walk started from `0` tends to `-∞` is
`R_w^+ / (R_w^- + R_w^+)`, with Solomon's convention `∞ / ∞ = 1`. -/
theorem randomEnvironmentWalk_prob_tendsToNegInfinity
    (hW : W.IsElliptic)
    (hfinite : R⁻[W] < ∞ ∨ R⁺[W] < ∞) :
    (P 0 : Measure Ω) {ω | Tendsto (fun n ↦ X n ω) atTop atBot} =
      solomonDirectionalSeriesRatio R⁺[W] R⁻[W] := by
  let μ : Measure Ω := (P 0 : Measure Ω)
  let A : Set Ω := {ω | Tendsto (fun n ↦ X n ω) atTop atBot}
  let B : Set Ω := {ω | Tendsto (fun n ↦ X n ω) atTop atTop}
  let ASlice : ℕ → Set Ω := fun N ↦
    {ω | Tendsto (fun n ↦ X n ω) atTop atBot ∧
      ∀ n : ℕ, X n ω < ((N + 1 : ℕ) : ℤ)}
  let BSlice : ℕ → Set Ω := fun N ↦
    {ω | Tendsto (fun n ↦ X n ω) atTop atTop ∧
      ∀ n : ℕ, -((N + 1 : ℕ) : ℤ) < X n ω}
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X :=
    inferInstance
  have hA_meas : MeasurableSet A := by
    simpa [A] using measurableSet_tendsto atBot (fun n ↦ hReal.measurable_process n)
  have hB_meas : MeasurableSet B := by
    simpa [B] using measurableSet_tendsto atTop (fun n ↦ hReal.measurable_process n)
  have hA_union : A = ⋃ N : ℕ, ASlice N := by
    simpa [A, ASlice] using tendstoAtBot_set_eq_iUnion_uniformUpperSlices X
  have hB_union : B = ⋃ N : ℕ, BSlice N := by
    simpa [B, BSlice] using tendstoAtTop_set_eq_iUnion_uniformLowerSlices X
  have hASlice_mono : Monotone ASlice := by
    intro m n hmn ω hω
    constructor
    · exact hω.1
    · intro k
      exact lt_of_lt_of_le (hω.2 k) (by
        exact_mod_cast Nat.succ_le_succ hmn)
  have hBSlice_mono : Monotone BSlice := by
    intro m n hmn ω hω
    constructor
    · exact hω.1
    · intro k
      have hbound : -((n + 1 : ℕ) : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by
        omega
      exact lt_of_le_of_lt hbound (hω.2 k)
  have hA_tendsto_enn :
      Tendsto (fun N : ℕ ↦ μ (ASlice N)) atTop (nhds (μ A)) := by
    simpa [μ, hA_union] using! (tendsto_measure_iUnion_atTop (μ := μ) hASlice_mono)
  have hB_tendsto_enn :
      Tendsto (fun N : ℕ ↦ μ (BSlice N)) atTop (nhds (μ B)) := by
    simpa [μ, hB_union] using! (tendsto_measure_iUnion_atTop (μ := μ) hBSlice_mono)
  have hA_tendsto :
      Tendsto (fun N : ℕ ↦ (μ (ASlice N)).toReal) atTop (nhds (μ A).toReal) := by
    rw [← ENNReal.tendsto_toReal_iff
      (fun N ↦ measure_ne_top μ (ASlice N))
      (measure_ne_top μ A)] at hA_tendsto_enn
    simpa [Measure.real_def] using hA_tendsto_enn
  have hB_tendsto :
      Tendsto (fun N : ℕ ↦ (μ (BSlice N)).toReal) atTop (nhds (μ B).toReal) := by
    rw [← ENNReal.tendsto_toReal_iff
      (fun N ↦ measure_ne_top μ (BSlice N))
      (measure_ne_top μ B)] at hB_tendsto_enn
    simpa [Measure.real_def] using hB_tendsto_enn
  have hASlice_le :
      ∀ N : ℕ, (μ (ASlice N)).toReal ≤ randomEnvironmentLeftExitPrefixRatio W N := by
    intro N
    calc
      (μ (ASlice N)).toReal
          ≤ F_A P X ({((N + 1 : ℕ) : ℤ)} : Set ℤ) 0 (-((N + 1 : ℕ) : ℤ)) := by
              simpa [μ, ASlice] using
                tendstoAtBot_uniformUpperSlice_real_le_leftBoundaryF_A
                  (W := W) (P := P) (X := X) N
      _ = randomEnvironmentLeftExitPrefixRatio W N := by
            simpa using
              twoRayLeftExitProbability_eq_prefixRatio
                (W := W) (P := P) (X := X) hW N
  have hBSlice_le :
      ∀ N : ℕ, (μ (BSlice N)).toReal ≤ randomEnvironmentRightExitPrefixRatio W N := by
    intro N
    calc
      (μ (BSlice N)).toReal
          ≤ F_A P X ({-((N + 1 : ℕ) : ℤ)} : Set ℤ) 0 (((N + 1 : ℕ) : ℤ)) := by
              simpa [μ, BSlice] using
                tendstoAtTop_uniformLowerSlice_real_le_rightBoundaryF_A
                  (W := W) (P := P) (X := X) N
      _ = randomEnvironmentRightExitPrefixRatio W N := by
            simpa using
              twoRayRightExitProbability_eq_prefixRatio
                (W := W) (P := P) (X := X) hW N
  have hdich :
      ∀ᵐ ω ∂μ, ω ∈ A ∪ B := by
    filter_upwards [randomEnvironmentEventuallyDirectional_ae_of_oneSeries_finite
      (W := W) (P := P) (X := X) hW hfinite] with ω hω
    simpa [A, B] using hω
  have hA_ae_compl : A =ᵐ[μ] Bᶜ := by
    filter_upwards [hdich] with ω hω
    apply propext
    constructor
    · intro hA hB
      exact (hA.not_tendsto disjoint_atBot_atTop) hB
    · intro hB
      rcases hω with hω | hω
      · exact hω
      · exact False.elim (hB hω)
  by_cases hleft_top : R⁻[W] = ∞
  · by_cases hright_top : R⁺[W] = ∞
    · exfalso
      rcases hfinite with hleft | hright
      · exact hleft.ne hleft_top
      · exact hright.ne hright_top
    · have hright_fin : R⁺[W] < ∞ := lt_top_iff_ne_top.2 hright_top
      have hA_zero_real :
          (μ A).toReal = 0 := by
        have hupper :
            Tendsto (fun N : ℕ ↦ randomEnvironmentLeftExitPrefixRatio W N) atTop (nhds (0 : ℝ)) :=
          rightPrefixRatio_tendsto_zero_of_leftSeries_eq_top (W := W) hW hright_fin hleft_top
        have hA_le_zero :
            (μ A).toReal ≤ 0 := by
          exact le_of_tendsto_of_tendsto' hA_tendsto hupper hASlice_le
        exact le_antisymm hA_le_zero ENNReal.toReal_nonneg
      have hA_zero : μ A = 0 := by
        by_contra hA_nonzero
        have hA_pos : 0 < (μ A).toReal := by
          exact ENNReal.toReal_pos hA_nonzero (measure_ne_top μ A)
        rw [hA_zero_real] at hA_pos
        exact lt_irrefl _ hA_pos
      rw [solomonDirectionalSeriesRatio_eq_div hright_fin, hleft_top, top_add]
      simpa [μ, A, hA_zero, hright_fin.ne]
  · have hleft_fin : R⁻[W] < ∞ := lt_top_iff_ne_top.2 hleft_top
    by_cases hright_top : R⁺[W] = ∞
    · have hB_zero_real :
          (μ B).toReal = 0 := by
        have hupper :
            Tendsto (fun N : ℕ ↦ randomEnvironmentRightExitPrefixRatio W N) atTop (nhds (0 : ℝ)) :=
          leftPrefixRatio_tendsto_zero_of_rightSeries_eq_top (W := W) hW hleft_fin hright_top
        have hB_le_zero :
            (μ B).toReal ≤ 0 := by
          exact le_of_tendsto_of_tendsto' hB_tendsto hupper hBSlice_le
        exact le_antisymm hB_le_zero ENNReal.toReal_nonneg
      have hB_zero : μ B = 0 := by
        by_contra hB_nonzero
        have hB_pos : 0 < (μ B).toReal := by
          exact ENNReal.toReal_pos hB_nonzero (measure_ne_top μ B)
        rw [hB_zero_real] at hB_pos
        exact lt_irrefl _ hB_pos
      have hμA : μ A = 1 := by
        calc
          μ A = μ Bᶜ := by simpa using! measure_congr hA_ae_compl
          _ = 1 - μ B := by
                exact MeasureTheory.prob_compl_eq_one_sub (μ := μ) (s := B) hB_meas
          _ = 1 := by simp [hB_zero]
      rw [solomonDirectionalSeriesRatio_eq_one hright_top]
      simpa [μ, A] using hμA
    · have hright_fin : R⁺[W] < ∞ := lt_top_iff_ne_top.2 hright_top
      have hA_upper :
          Tendsto
            (fun N : ℕ ↦ randomEnvironmentLeftExitPrefixRatio W N)
            atTop
            (nhds
              (R⁺[W].toReal / (R⁻[W].toReal + R⁺[W].toReal))) :=
        twoRayPrefixRatio_tendsto_of_bothFinite (W := W) hW hleft_fin hright_fin
      have hB_upper :
          Tendsto
            (fun N : ℕ ↦ randomEnvironmentRightExitPrefixRatio W N)
            atTop
            (nhds
              (R⁻[W].toReal / (R⁻[W].toReal + R⁺[W].toReal))) :=
        leftPrefixRatio_tendsto_of_bothFinite (W := W) hW hleft_fin hright_fin
      have hA_real_le :
          (μ A).toReal ≤ R⁺[W].toReal / (R⁻[W].toReal + R⁺[W].toReal) :=
        le_of_tendsto_of_tendsto' hA_tendsto hA_upper hASlice_le
      have hB_real_le :
          (μ B).toReal ≤ R⁻[W].toReal / (R⁻[W].toReal + R⁺[W].toReal) :=
        le_of_tendsto_of_tendsto' hB_tendsto hB_upper hBSlice_le
      have hA_real_compl :
          (μ A).toReal = 1 - (μ B).toReal := by
        calc
          (μ A).toReal = (μ Bᶜ).toReal := by
            simpa using! congrArg ENNReal.toReal (measure_congr hA_ae_compl)
          _ = (1 - μ B).toReal := by
            rw [MeasureTheory.prob_compl_eq_one_sub (μ := μ) (s := B) hB_meas]
          _ = 1 - (μ B).toReal := by
            have hμB_le_one : μ B ≤ 1 := by
              simpa [μ] using (show μ B ≤ μ Set.univ from measure_mono (by intro ω hω; simp))
            simpa using ENNReal.toReal_sub_of_le hμB_le_one (by simp : (1 : ℝ≥0∞) ≠ ∞)
      have hA_real_ge :
          R⁺[W].toReal / (R⁻[W].toReal + R⁺[W].toReal) ≤ (μ A).toReal := by
        have hcompl :
            1 -
              (R⁻[W].toReal / (R⁻[W].toReal + R⁺[W].toReal)) =
                R⁺[W].toReal / (R⁻[W].toReal + R⁺[W].toReal) := by
          have hsum_ne :
              R⁻[W].toReal + R⁺[W].toReal ≠ 0 := by
            exact (add_pos
              (ENNReal.toReal_pos ((randomEnvironmentLeftSeries_pos (W := W)).ne') hleft_fin.ne)
              (ENNReal.toReal_pos ((randomEnvironmentRightSeries_pos (W := W) hW).ne')
                hright_fin.ne)).ne'
          field_simp [hsum_ne]
          ring
        rw [hA_real_compl]
        linarith
      have hA_real :
          (μ A).toReal = R⁺[W].toReal / (R⁻[W].toReal + R⁺[W].toReal) :=
        le_antisymm hA_real_le hA_real_ge
      have hsum_pos : 0 < R⁻[W].toReal + R⁺[W].toReal := by
        exact add_pos
          (ENNReal.toReal_pos ((randomEnvironmentLeftSeries_pos (W := W)).ne') hleft_fin.ne)
          (ENNReal.toReal_pos ((randomEnvironmentRightSeries_pos (W := W) hW).ne') hright_fin.ne)
      have hsum_ne_zero : R⁻[W] + R⁺[W] ≠ 0 := by
        intro hsum
        have hsum_real : (R⁻[W] + R⁺[W]).toReal = 0 := by
          simpa using congrArg ENNReal.toReal hsum
        have hsum_toReal :
            (R⁻[W] + R⁺[W]).toReal = R⁻[W].toReal + R⁺[W].toReal := by
          rw [ENNReal.toReal_add hleft_fin.ne hright_fin.ne]
        have hsum_real_pos : 0 < (R⁻[W] + R⁺[W]).toReal := by
          rw [hsum_toReal]
          exact hsum_pos
        rw [hsum_real] at hsum_real_pos
        exact lt_irrefl _ hsum_real_pos
      have htarget_ne_top :
          solomonDirectionalSeriesRatio R⁺[W] R⁻[W] ≠ ∞ := by
        rw [solomonDirectionalSeriesRatio_eq_div hright_fin]
        exact ENNReal.div_ne_top hright_fin.ne hsum_ne_zero
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) htarget_ne_top).mp
      rw [solomonDirectionalSeriesRatio_eq_div hright_fin]
      have hsum_ne_top : R⁻[W] + R⁺[W] ≠ ∞ := by
        exact (ENNReal.add_ne_top).2 ⟨hleft_fin.ne, hright_fin.ne⟩
      have hA_real' :
          (μ A).toReal = R⁺[W].toReal / (R⁻[W] + R⁺[W]).toReal := by
        rw [ENNReal.toReal_add hleft_fin.ne hright_fin.ne]
        exact hA_real
      simpa [μ, A, Measure.real_def, ENNReal.toReal_div, hright_fin.ne, hsum_ne_zero, hsum_ne_top]
        using hA_real'

/-- For an elliptic environment, if `R_w^- < ∞` or `R_w^+ < ∞`, then the
probability that the walk started from `0` tends to `+∞` is
`R_w^- / (R_w^- + R_w^+)`, with Solomon's convention `∞ / ∞ = 1`. -/
theorem randomEnvironmentWalk_prob_tendsToPosInfinity
    (hW : W.IsElliptic)
    (hfinite : R⁻[W] < ∞ ∨ R⁺[W] < ∞) :
    (P 0 : Measure Ω) {ω | Tendsto (fun n ↦ X n ω) atTop atTop} =
      solomonDirectionalSeriesRatio R⁻[W] R⁺[W] := by
  let A : Set Ω := {ω | Tendsto (fun n ↦ X n ω) atTop atBot}
  let B : Set Ω := {ω | Tendsto (fun n ↦ X n ω) atTop atTop}
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X :=
    inferInstance
  have hA_meas : MeasurableSet A := by
    -- Proof comment: convergence to `-∞` is measurable because each coordinate map `ω ↦ X n ω`
    -- is measurable and `atBot` is a measurable target filter on the discrete state space `ℤ`.
    simpa [A] using measurableSet_tendsto atBot (fun n ↦ hReal.measurable_process n)
  have hdich :
      ∀ᵐ ω ∂(P 0 : Measure Ω), ω ∈ A ∪ B := by
    filter_upwards [randomEnvironmentEventuallyDirectional_ae_of_oneSeries_finite
      (W := W) (P := P) (X := X) hW hfinite] with ω hω
    simpa [A, B] using hω
  have hB_ae : B =ᵐ[(P 0 : Measure Ω)] Aᶜ := by
    filter_upwards [hdich] with ω hω
    apply propext
    constructor
    · intro hB hA
      exact (hA.not_tendsto disjoint_atBot_atTop) hB
    · intro hA
      rcases hω with hω | hω
      · exact False.elim (hA hω)
      · exact hω
  -- Proof comment: the transient dichotomy from the finite-visits endgame identifies the `+∞`
  -- event with the complement of the `-∞` event, so only the algebra of Solomon's two ratios
  -- remains once the negative-direction theorem is substituted.
  change (P 0 : Measure Ω) B = solomonDirectionalSeriesRatio R⁻[W] R⁺[W]
  calc
    (P 0 : Measure Ω) B = (P 0 : Measure Ω) Aᶜ := by
      simpa using! measure_congr hB_ae
    _ = 1 - (P 0 : Measure Ω) A := by
      rw [measure_compl hA_meas (measure_ne_top _ _), measure_univ]
    _ = 1 - solomonDirectionalSeriesRatio R⁺[W] R⁻[W] := by
      rw [randomEnvironmentWalk_prob_tendsToNegInfinity
        (W := W) (P := P) (X := X) hW hfinite]
    _ = solomonDirectionalSeriesRatio R⁻[W] R⁺[W] := by
      exact solomonDirectionalSeriesRatio_compl
        (htoward_pos := randomEnvironmentRightSeries_pos (W := W) hW)
        (haway_pos := randomEnvironmentLeftSeries_pos (W := W))
        (hfinite := hfinite.elim Or.inr Or.inl)

/-- For an elliptic environment, if `R_w^- = ∞` and `R_w^+ = ∞`, then
`liminf X_n = -∞` almost surely. -/
theorem randomEnvironmentWalk_ae_hasLiminfEqNegInfinity
    (hW : W.IsElliptic) (hleft : R⁻[W] = ∞) (hright : R⁺[W] = ∞) :
    ∀ᵐ ω ∂(P 0 : Measure Ω), liminf (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop = ⊥ := by
  have hhitAll :
      ∀ᵐ ω ∂(P 0 : Measure Ω),
        (∀ m : ℕ, ∃ n : ℕ, X n ω = -((m : ℤ))) ∧
          ∀ m : ℕ, ∃ n : ℕ, X n ω = m :=
    randomEnvironmentHitsEveryInteger_ae_of_bothSeries_eq_top W P X hW hleft hright
  filter_upwards [hhitAll] with ω hω
  exact
    (integerPath_liminf_eq_bot_and_limsup_eq_top_of_hitsEveryInteger
      (fun n ↦ X n ω) hω.1 hω.2).1

/-- For an elliptic environment, if `R_w^- = ∞` and `R_w^+ = ∞`, then
`limsup X_n = +∞` almost surely. -/
theorem randomEnvironmentWalk_ae_hasLimsupEqPosInfinity
    (hW : W.IsElliptic) (hleft : R⁻[W] = ∞) (hright : R⁺[W] = ∞) :
    ∀ᵐ ω ∂(P 0 : Measure Ω), limsup (fun n ↦ (((X n ω : ℤ) : ℝ) : EReal)) atTop = ⊤ := by
  have hhitAll :
      ∀ᵐ ω ∂(P 0 : Measure Ω),
        (∀ m : ℕ, ∃ n : ℕ, X n ω = -((m : ℤ))) ∧
          ∀ m : ℕ, ∃ n : ℕ, X n ω = m :=
    randomEnvironmentHitsEveryInteger_ae_of_bothSeries_eq_top W P X hW hleft hright
  filter_upwards [hhitAll] with ω hω
  exact
    (integerPath_liminf_eq_bot_and_limsup_eq_top_of_hitsEveryInteger
      (fun n ↦ X n ω) hω.1 hω.2).2

end ProbabilityTheory
