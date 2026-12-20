/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PartialSum.Blocks
import Mathlib.Tactic.Linarith

/-!
# First threshold crossings of partial sums

A one-sided hit occurs when a partial sum at an index from `1`
through `n` reaches a given threshold. The hit event is the disjoint
union of the events specifying the first crossing index, and its
indicator is the sum of their indicators.

Each first-crossing event can be read from a measurable set of
finite prefixes of the increments. This yields null measurability
when the increments are almost everywhere measurable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory

universe u

variable {Ω : Type u}

noncomputable section

/-- The event that one of the first `n` partial sums reaches `t`. -/
@[expose] def oneSidedHitEvent (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) : Set Ω :=
  {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ partialSum X k ω}

namespace ProbabilityTheory

/-- The event that `k` is the first partial-sum index reaching `t`. -/
@[expose] def firstHitEvent (X : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) : Set Ω :=
  {ω | (∀ j ∈ Finset.Icc 1 (k - 1), partialSum X j ω < t) ∧ t ≤ partialSum X k ω}

/-- Two different first-hit layers cannot occur simultaneously. -/
lemma firstHitEvent_disjoint (X : ℕ → Ω → ℝ) {n k l : ℕ} (hk : k ∈ Finset.Icc 1 n)
    (hl : l ∈ Finset.Icc 1 n) (hkl : k ≠ l) (t : ℝ) :
    Disjoint (firstHitEvent X t k) (firstHitEvent X t l) := by
  rw [Set.disjoint_iff]
  intro ω hω
  rcases hω with ⟨hkω, hlω⟩
  rcases hkω with ⟨hkprev, hkge⟩
  rcases hlω with ⟨hlprev, hlge⟩
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · -- The later first-hit condition forces the earlier partial sum to stay below `t`.
    have hkIcc := Finset.mem_Icc.mp hk
    have hk_mem : k ∈ Finset.Icc 1 (l - 1) := by
      exact Finset.mem_Icc.mpr ⟨hkIcc.1, Nat.le_pred_of_lt hlt⟩
    exact not_lt_of_ge hkge (hlprev k hk_mem)
  · -- Swapping the roles of `k` and `l` gives the symmetric contradiction.
    have hlIcc := Finset.mem_Icc.mp hl
    have hl_mem : l ∈ Finset.Icc 1 (k - 1) := by
      exact Finset.mem_Icc.mpr ⟨hlIcc.1, Nat.le_pred_of_lt hlt⟩
    exact not_lt_of_ge hlge (hkprev l hl_mem)

/-- Every hit belongs to its least hitting layer. -/
lemma exists_firstHitEvent (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω)
    (hω : ω ∈ oneSidedHitEvent X n t) :
    ∃ k ∈ Finset.Icc 1 n, ω ∈ firstHitEvent X t k := by
  let p : ℕ → Prop := fun k ↦ k ∈ Finset.Icc 1 n ∧ t ≤ partialSum X k ω
  have hp : ∃ k, p k := hω
  refine ⟨Nat.find hp, (Nat.find_spec hp).1, ?_⟩
  refine ⟨?_, (Nat.find_spec hp).2⟩
  intro j hj
  by_contra hjge
  have hjIcc := Finset.mem_Icc.mp hj
  have hfindIcc := Finset.mem_Icc.mp (Nat.find_spec hp).1
  have hj_mem : j ∈ Finset.Icc 1 n := by
    refine Finset.mem_Icc.mpr ⟨hjIcc.1, le_of_lt ?_⟩
    calc
      j ≤ Nat.find hp - 1 := hjIcc.2
      _ < Nat.find hp := Nat.sub_lt (by linarith) (by omega)
      _ ≤ n := hfindIcc.2
  have hj_lt_find : j < Nat.find hp := by
    calc
      j ≤ Nat.find hp - 1 := hjIcc.2
      _ < Nat.find hp := Nat.sub_lt (by linarith) (by omega)
  exact (Nat.find_min hp hj_lt_find) ⟨hj_mem, not_lt.mp hjge⟩

/-- The one-sided hit indicator is the sum of the disjoint one-sided
first-hit layer indicators. -/
lemma first_hit_indicator_sum_eq_hit_indicator (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) :
    (fun ω ↦ Finset.sum (Finset.Icc 1 n)
      (fun k ↦ Set.indicator (firstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω)) =
      Set.indicator (oneSidedHitEvent X n t) (fun _ ↦ (1 : ℝ)) := by
  funext ω
  by_cases hω : ω ∈ oneSidedHitEvent X n t
  · rcases exists_firstHitEvent X n t ω hω with ⟨k, hk, hkω⟩
    -- On the hit event, exactly the first hitting layer contributes `1`.
    rw [Finset.sum_eq_single k]
    · simp [hω, hkω]
    · intro l hl hlk
      have hdisj := firstHitEvent_disjoint X hk hl hlk.symm t
      have hl_not : ω ∉ firstHitEvent X t l := by
        intro hlω
        exact (Set.disjoint_left.mp hdisj) hkω hlω
      simp [hl_not]
    · intro hk_not_mem
      exact False.elim (hk_not_mem hk)
  · have hnone : ∀ k ∈ Finset.Icc 1 n, ω ∉ firstHitEvent X t k := by
      intro k hk hkω
      exact hω ⟨k, hk, hkω.2⟩
    -- Off the hit event, all first-hit indicators vanish.
    have hsum :
        Finset.sum (Finset.Icc 1 n)
          (fun k ↦ Set.indicator (firstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      simp [hnone k hk]
    rw [hsum]
    simp [hω]

/-- The tuple-space first-hit event for the one-sided threshold `t`. -/
@[expose] def firstHitPrefixSet (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  (⋂ j ∈ Finset.Icc 1 (k - 1), {z | prefixVec k z j < t}) ∩ {z | t ≤ prefixVec k z k}

/-- The one-sided tuple-space first-hit set is measurable. -/
lemma measurableSet_firstHitPrefixSet (k : ℕ) (t : ℝ) :
    MeasurableSet (firstHitPrefixSet k t) := by
  -- The first-hit condition is a finite intersection of measurable threshold sets.
  have hprev :
      MeasurableSet (⋂ j ∈ Finset.Icc 1 (k - 1), {z : Fin k → ℝ | prefixVec k z j < t}) := by
    refine Finset.measurableSet_biInter (Finset.Icc 1 (k - 1)) fun j _ ↦ ?_
    exact measurableSet_lt (measurable_prefixVec k j) measurable_const
  have hlast : MeasurableSet {z : Fin k → ℝ | t ≤ prefixVec k z k} :=
    measurableSet_le measurable_const (measurable_prefixVec k k)
  simpa [firstHitPrefixSet] using hprev.inter hlast

/-- Evaluating the tuple first-hit condition on the first `k`
coordinates of a sample path recovers the concrete first-hit layer. -/
lemma prefixTuple_mem_firstHitPrefixSet_iff (Y : ℕ → Ω → ℝ) {k : ℕ} (a : ℝ) (ω : Ω) :
    (fun i : Fin k ↦ Y i ω) ∈ firstHitPrefixSet k a ↔ ω ∈ firstHitEvent Y a k := by
  -- Proof comment: each tuple prefix sum rewrites to the corresponding concrete partial sum.
  constructor
  · intro hz
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hzj := Set.mem_iInter.1 (Set.mem_iInter.1 hz.1 j) hj
      simpa [prefixVec_eq_partialSum Y (le_trans hj'.2 (Nat.sub_le _ _)) ω] using hzj
    · simpa [prefixVec_eq_partialSum Y (show k ≤ k by rfl) ω] using hz.2
  · intro hω
    rcases hω with ⟨hprev, hkge⟩
    refine ⟨?_, ?_⟩
    · refine Set.mem_iInter.2 fun j ↦ Set.mem_iInter.2 fun hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      simpa [prefixVec_eq_partialSum Y (le_trans hj'.2 (Nat.sub_le _ _)) ω] using
        hprev j hj
    · simpa [prefixVec_eq_partialSum Y (show k ≤ k by rfl) ω] using hkge

/-- A first-hit layer is null measurable when the first `k` increments are a.e.-measurable,
since it is the preimage of a measurable prefix cylinder. -/
lemma nullMeasurableSet_firstHitEvent [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ℕ → Ω → ℝ) (a : ℝ) (k : ℕ) (hY : ∀ i : Fin k, AEMeasurable (Y i) μ) :
    NullMeasurableSet (firstHitEvent Y a k) μ := by
  let prefixTuple : Ω → Fin k → ℝ := fun ω i ↦ Y i ω
  have hPrefixAe : AEMeasurable prefixTuple μ := AEMeasurable.of_eval hY
  have hPreimage :
      NullMeasurableSet (prefixTuple ⁻¹' firstHitPrefixSet k a) μ :=
    hPrefixAe.nullMeasurableSet_preimage (measurableSet_firstHitPrefixSet k a)
  convert hPreimage using 1
  ext ω
  simp [prefixTuple, prefixTuple_mem_firstHitPrefixSet_iff Y a ω]

/-- The hit event is the finite union of its first-hit layers. -/
lemma biUnion_firstHitEvent_eq_oneSidedHitEvent (Y : ℕ → Ω → ℝ) (n : ℕ) (a : ℝ) :
    (⋃ k ∈ Finset.Icc 1 n, firstHitEvent Y a k) = oneSidedHitEvent Y n a := by
  -- Proof comment: each hitting path has a least hitting index, and every first-hit layer point
  -- is tautologically a hit point.
  ext ω
  constructor
  · intro hω
    simp only [Set.mem_iUnion] at hω
    rcases hω with ⟨k, hk, hkω⟩
    exact ⟨k, hk, hkω.2⟩
  · intro hω
    rcases exists_firstHitEvent Y n a ω hω with ⟨k, hk, hkω⟩
    exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk, hkω⟩⟩

/-- If the terminal partial sum is at least a positive level `a`, the path has hit `a` by time
`n`. -/
lemma terminalGe_subset_oneSidedHitEvent (Y : ℕ → Ω → ℝ) (n : ℕ) (a : ℝ) (ha : 0 < a) :
    {ω | a ≤ partialSum Y n ω} ⊆ oneSidedHitEvent Y n a := by
  -- Proof comment: the terminal time `n` itself witnesses the hit, once `n = 0` is ruled out by
  -- `partialSum Y 0 = 0` and `a > 0`.
  intro ω hω
  have hn_pos : 0 < n := by
    by_contra hn_pos
    have hn_zero : n = 0 := Nat.eq_zero_of_not_pos hn_pos
    have : a ≤ 0 := by simpa [hn_zero, partialSum] using hω
    linarith
  exact ⟨n, Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hn_pos, le_rfl⟩, hω⟩

end ProbabilityTheory
