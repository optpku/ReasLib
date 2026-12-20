/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Escape
public import ReasLib.Probability.Process.FirstHit
public import ReasLib.Probability.Process.Markov.Matrix
import ReasLib.Probability.Process.Markov.StationaryPath

/-!
# Escape to a state before returning

For a countable-state matrix chain started at `a`, the probability of
reaching `z ≠ a` before the first positive return to `a` is a one-step
average. From the state reached after that step, the integrand is the
probability that the first entrance into `{a, z}` lands at `z`. The
restarted entrance search includes time zero, so it counts an immediate
step to `z`.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

variable {E Ω : Type*}

/-- Reindexing the positive-time witness by one step makes time zero available on the tail. -/
private theorem escapeWitness_iff_tailHitBefore (X : ℕ → Ω → E) (a z : E) (ω : Ω) :
    (∃ n : ℕ, 0 < n ∧ X n ω = z ∧
      ∀ m : ℕ, 0 < m → m ≤ n → X m ω ≠ a) ↔
        ∃ n : ℕ, X (n + 1) ω = z ∧
          ∀ m : ℕ, m ≤ n → X (m + 1) ω ≠ a := by
  constructor
  · rintro ⟨n, hn_pos, hnZ, hAvoid⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
    refine ⟨m, hnZ, ?_⟩
    intro j hj
    exact hAvoid (j + 1) (Nat.succ_pos _) (Nat.succ_le_succ hj)
  · rintro ⟨n, hnZ, hAvoid⟩
    refine ⟨n + 1, Nat.succ_pos _, hnZ, ?_⟩
    intro m hm_pos hm_le
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
    exact hAvoid j (Nat.succ_le_succ_iff.mp hm_le)

/-- A finite first hit of `{z, a}` from time `k` lands at `z` exactly when the trajectory
visits `z` at some time `n ≥ k` while avoiding `a` throughout `[k,n]`. -/
private theorem hitsBoundaryAtTarget_iff_exists (u : ℕ → Ω → E)
    {a z : E} (haz : a ≠ z) (k : ℕ) (ω : Ω) :
    (hittingAfter u
        (insert z ({a} : Set E)) k ω < ⊤ ∧
        stoppedValue u
            (hittingAfter u
              (insert z ({a} : Set E)) k) ω =
          z) ↔
      ∃ n : ℕ, k ≤ n ∧ u n ω = z ∧
        ∀ m : ℕ, k ≤ m → m ≤ n → u m ω ≠ a := by
  let s : Set E :=
    insert z ({a} : Set E)
  constructor
  · rintro ⟨hfin, hstop⟩
    have hne_top : hittingAfter u s k ω ≠ ⊤ := ne_of_lt hfin
    lift hittingAfter u s k ω to ℕ using hne_top with n hn
    have hidx : (hittingAfter u s k ω).untopA = n := by
      rw [← hn, WithTop.untopA_eq_untop (by simp)]
      exact (WithTop.untop_eq_iff (by simp)).2 rfl
    have hk : k ≤ n := by
      have hk' := le_hittingAfter (u := u) (s := s) (n := k) ω
      rw [← hn] at hk'
      exact_mod_cast hk'
    have hz : u n ω = z := by
      -- Proof comment: identifying the finite hitting time with `n` turns the stopped-value
      -- condition into the concrete endpoint equality `u n ω = z`.
      change stoppedValue u (hittingAfter u s k) ω = z at hstop
      rw [stoppedValue, hidx] at hstop
      exact hstop
    refine ⟨n, hk, hz, ?_⟩
    intro m hkm hmn hmA
    have hτ_le_m :
        hittingAfter u s k ω ≤ m :=
      hittingAfter_le_of_mem (u := u) (s := s) (n := k) (i := m) (ω := ω) hkm <| by
        simp [s, hmA]
    have hn_le_m : n ≤ m := by
      rw [← hn] at hτ_le_m
      simpa using hτ_le_m
    have hm_eq : m = n := le_antisymm hmn hn_le_m
    have : a = z := ((hm_eq ▸ hmA).symm.trans hz)
    exact haz this
  · rintro ⟨n, hkn, hnz, havoid⟩
    have hτ_le_n :
        hittingAfter u s k ω ≤ n :=
      hittingAfter_le_of_mem (u := u) (s := s) (n := k) (i := n) (ω := ω) hkn <| by
        simp [s, hnz]
    have hne_top0 : hittingAfter u s k ω ≠ ⊤ := by
      intro htop
      simp [htop] at hτ_le_n
    lift hittingAfter u s k ω to ℕ using hne_top0 with t ht
    have hidx : (hittingAfter u s k ω).untopA = t := by
      rw [← ht, WithTop.untopA_eq_untop (by simp)]
      exact (WithTop.untop_eq_iff (by simp)).2 rfl
    have hkt : k ≤ t := by
      have hkt' := le_hittingAfter (u := u) (s := s) (n := k) ω
      rw [← ht] at hkt'
      exact_mod_cast hkt'
    have htn : t ≤ n := by
      exact WithTop.coe_le_coe.mp hτ_le_n
    have hne_top : hittingAfter u s k ω ≠ ⊤ := by
      rw [← ht]
      exact WithTop.coe_ne_top
    have ht_mem : u t ω ∈ s := by
      simpa [hidx] using
        hittingAfter_mem_set_of_ne_top (u := u) (s := s) (n := k) (ω := ω) hne_top
    have ht_not_a : u t ω ≠ a := havoid t hkt htn
    have htz : u t ω = z := by
      exact ((Set.mem_insert_iff.mp ht_mem).resolve_right
        (fun h ↦ ht_not_a (Set.mem_singleton_iff.mp h)))
    have hltop : hittingAfter u s k ω < ⊤ := lt_of_le_of_ne le_top hne_top
    refine ⟨hltop, ?_⟩
    -- Proof comment: the finite first hit belongs to `insert z {a}` and cannot be `a`, so the
    -- stopped value is forced to be `z`.
    change stoppedValue u (hittingAfter u s k) ω = z
    rw [stoppedValue, hidx]
    exact htz

/-- The paths that visit `z` before any visit to `a`, allowing a visit at time zero. -/
private def hitBeforePathEvent (a z : E) : Set (ℕ → E) :=
  {ξ | ∃ n : ℕ, ξ n = z ∧
      ∀ m : ℕ, m ≤ n → ξ m ≠ a}

variable [MeasurableSpace E]

/-- Avoiding `a` through the first `n + 1` coordinates is a measurable path event. -/
private theorem measurableSet_avoidThroughPathEvent [MeasurableSingletonClass E] (a : E) (n : ℕ) :
    MeasurableSet {ξ : ℕ → E | ∀ m : ℕ, m ≤ n → ξ m ≠ a} := by
  induction n with
  | zero =>
      -- Proof comment: at time `0`, the event is the singleton-complement condition `ξ 0 ≠ a`.
      have hEq :
          {ξ : ℕ → E | ∀ m : ℕ, m ≤ 0 → ξ m ≠ a} =
            {ξ : ℕ → E | ξ 0 ≠ a} := by
        ext ξ
        constructor
        · intro hξ
          exact hξ 0 le_rfl
        · intro hξ m hm
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
          simpa [hm0] using hξ
      rw [hEq]
      change MeasurableSet (((fun ξ : ℕ → E ↦ ξ 0) ⁻¹' ({a} : Set _))ᶜ)
      simpa using ((measurable_pi_apply 0) (measurableSet_singleton a)).compl
  | succ n ih =>
      have hEq :
          {ξ : ℕ → E | ∀ m : ℕ, m ≤ n.succ → ξ m ≠ a} =
            {ξ : ℕ → E | ∀ m : ℕ, m ≤ n → ξ m ≠ a} ∩
              {ξ : ℕ → E | ξ n.succ ≠ a} := by
        ext ξ
        constructor
        · intro hξ
          refine ⟨?_, ?_⟩
          · intro m hm
            exact hξ m (Nat.le_trans hm (Nat.le_succ n))
          · exact hξ n.succ le_rfl
        · rintro ⟨hprefix, hlast⟩ m hm
          rcases Nat.le_or_eq_of_le_succ hm with hm' | rfl
          · exact hprefix m hm'
          · exact hlast
      -- Proof comment: split the finite avoidance condition into the previous prefix event and
      -- the last-coordinate inequality.
      rw [hEq]
      change MeasurableSet
        ({ξ : ℕ → E | ∀ m : ℕ, m ≤ n → ξ m ≠ a} ∩
          (((fun ξ : ℕ → E ↦ ξ n.succ) ⁻¹' ({a} : Set _))ᶜ))
      exact ih.inter (((measurable_pi_apply n.succ) (measurableSet_singleton a)).compl)

/-- The event of hitting `z` before `a` is a countable union of measurable cylinder events. -/
private theorem measurableSet_hitBeforePathEvent [MeasurableSingletonClass E] (a z : E) :
    MeasurableSet (hitBeforePathEvent a z) := by
  let cylinders : ℕ → Set (ℕ → E) :=
    fun n ↦ {ξ | ξ n = z ∧ ∀ m : ℕ, m ≤ n → ξ m ≠ a}
  have hEq : hitBeforePathEvent a z = ⋃ n : ℕ, cylinders n := by
    ext ξ
    simp [hitBeforePathEvent, cylinders]
  rw [hEq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  change MeasurableSet
    (((fun ξ : ℕ → E ↦ ξ n) ⁻¹' ({z} : Set _)) ∩
      {ξ : ℕ → E | ∀ m : ℕ, m ≤ n → ξ m ≠ a})
  refine ((measurable_pi_apply n) (measurableSet_singleton z)).inter ?_
  exact measurableSet_avoidThroughPathEvent a n

section

variable [MeasurableSpace Ω] [DiscreteMeasurableSpace E] [Countable E]
variable {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]

/-- Escape from `a` to `z` before returning to `a` is the mass of the hit-before-return
event on the one-step tail under the path law started at `a`. -/
private theorem escapeToSingletonProbability_eq_tailEvent_mass (a z : E) :
    escapeToSetProbability P X a {z} =
      realizationPathKernel (p := p) P X a
        ((fun (ξ : ℕ → E) n ↦ ξ (n + 1)) ⁻¹' hitBeforePathEvent a z) := by
  have hEvent :
      {ω | ∃ n : ℕ, 0 < n ∧ X n ω ∈ ({z} : Set E) ∧
          ∀ m : ℕ, 0 < m → m ≤ n → X m ω ≠ a} =
        (fun (ω : Ω) (n : ℕ) ↦ X n ω) ⁻¹'
          ((fun (ξ : ℕ → E) n ↦ ξ (n + 1)) ⁻¹' hitBeforePathEvent a z) := by
    ext ω
    exact escapeWitness_iff_tailHitBefore X a z ω
  rw [escapeToSetProbability_def, hEvent, realizationPathKernel_apply]
  exact (Measure.map_apply (μ := (P a : Measure Ω))
    (measurable_pi_iff.2 hReal.measurable_process)
    (Stream'.measurable_tail (measurableSet_hitBeforePathEvent a z))).symm

/-- The unshifted path event has real mass equal to the finite first-entrance probability
at `z` when the search for either `a` or `z` starts at time zero. -/
private theorem realizationPathKernel_real_hitBeforePathEvent_eq_F_A
    {a z : E} (haz : a ≠ z) (y : E) :
    (realizationPathKernel (p := p) P X y).real (hitBeforePathEvent a z) =
      F_A P X {a} y z := by
  have hEvent :
      (fun (ω : Ω) (n : ℕ) ↦ X n ω) ⁻¹' hitBeforePathEvent a z =
        firstEntranceAtStateEvent X {a} z := by
    ext ω
    simpa [hitBeforePathEvent, firstEntranceAtStateEvent] using
      (hitsBoundaryAtTarget_iff_exists X haz 0 ω).symm
  rw [realizationPathKernel_apply, Measure.real_def,
    Measure.map_apply (measurable_pi_iff.2 hReal.measurable_process)
      (measurableSet_hitBeforePathEvent a z), hEvent]
  rfl

/-- For a realized matrix-kernel walk on a countable discrete measurable state space, the
probability of hitting `z` before the first positive return to `a` is the one-step average of
the first-entrance probability at `z` before `a`, allowing time zero after the restart. -/
theorem escapeToSingletonProbability_eq_integral_firstHit {a z : E} (haz : a ≠ z) :
    escapeToSetProbability P X a {z} =
      ENNReal.ofReal (∫ y, F_A P X {a} y z ∂(discreteMatrixKernel p a)) := by
  let B := hitBeforePathEvent a z
  have hB : MeasurableSet B := measurableSet_hitBeforePathEvent a z
  have havg := realizationPathKernel_iterateTail_real_eq_kernelAverage
    (p := p) (P := P) (X := X) hB a 1
  dsimp only [B] at havg
  simp only [Function.iterate_one, pow_one,
    realizationPathKernel_real_hitBeforePathEvent_eq_F_A (p := p) (P := P) (X := X) haz] at havg
  rw [escapeToSingletonProbability_eq_tailEvent_mass (p := p), ← havg, Measure.real_def]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

end

end ProbabilityTheory
