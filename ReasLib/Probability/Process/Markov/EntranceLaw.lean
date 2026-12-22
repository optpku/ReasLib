/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.Restart
public import ReasLib.Probability.Process.EntranceTime
public import ReasLib.Probability.Process.GreenFunction
import Mathlib.Tactic

/-!
# Laws of successive entrance times

Successive entrances at a state `y` count visits at strictly positive
times. For a Markov realization started at `x`, the probability that the
`k`th entrance is finite is the first-hit probability from `x` to `y`
times the return probability from `y` to itself raised to `k - 1`.
The positive-time Green function also has a series representation obtained
by summing the probabilities of these finite entrance events.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E] [MeasurableSingletonClass E]
variable {κ : ℕ → Kernel E E}
variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}

/-- A bound on the infimum of a set of natural times in `ℕ∞` is
equivalent to a bounded witness in that set. -/
private lemma sInf_natImage_le_iff {S : Set ℕ} {N : ℕ} :
    sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' S) ≤ N ↔ ∃ n ∈ S, n ≤ N := by
  -- Proof comment: if the image set is nonempty, its infimum is the least witness in `S`; if
  -- the set is empty, the infimum is `⊤`, so neither side can hold.
  by_cases hS : S.Nonempty
  · have hsInf :
        sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' S) = (((sInf S : ℕ) : ℕ∞)) := by
      simpa using! (WithTop.coe_sInf' hS (OrderBot.bddBelow S)).symm
    constructor
    · intro h
      refine ⟨sInf S, Nat.sInf_mem hS, ?_⟩
      have hsInf_leN : (((sInf S : ℕ) : ℕ∞)) ≤ N := by
        simpa [hsInf] using h
      exact_mod_cast hsInf_leN
    · rintro ⟨n, hnS, hnN⟩
      have hsInf_le_nat : (sInf S : ℕ) ≤ n := Nat.sInf_le hnS
      have hsInf_leN_nat : (sInf S : ℕ) ≤ N := hsInf_le_nat.trans hnN
      have hsInf_leN : (((sInf S : ℕ) : ℕ∞)) ≤ N := by
        exact_mod_cast hsInf_leN_nat
      simpa [hsInf] using hsInf_leN
  · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    subst hS_empty
    simp

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The successor entrance time is bounded by `N` exactly when there is
some visit to `y` by time `N` that occurs strictly after the previous entrance. -/
lemma iteratedEntranceTime_succ_le_iff_existsHitAfter
    (Y : ℕ → Ω → E) (y : E) (ω : Ω) (k : ℕ+) (N : ℕ) :
    (iteratedEntranceTime Y y (k + 1)) ω ≤ N ↔ ∃ n : ℕ, (iteratedEntranceTime Y y k) ω < n ∧ n ≤ N ∧ Y n ω = y := by
  -- Proof comment: unfold the recursive successor step and replace the `sInf` bound by the
  -- existence of one bounded future hit.
  rw [iteratedEntranceTime_succ]
  rw [sInf_natImage_le_iff]
  constructor
  · rintro ⟨n, hn, hnN⟩
    exact ⟨n, hn.1, hnN, hn.2⟩
  · rintro ⟨n, hτ, hnN, hy⟩
    exact ⟨n, ⟨hτ, hy⟩, hnN⟩

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Every iterated entrance time is at least its positive index. -/
lemma iteratedEntranceTime_index_le
    (Y : ℕ → Ω → E) (y : E) (ω : Ω) :
    ∀ k : ℕ+, ((k : ℕ) : ℕ∞) ≤ (iteratedEntranceTime Y y k) ω := by
  intro k
  induction k using PNat.recOn with
  | one =>
      -- Proof comment: the first entrance time starts searching at time `1`.
      change (1 : ℕ∞) ≤ iteratedEntranceTime Y y 1 ω
      rw [iteratedEntranceTime_one]
      exact le_hittingAfter (u := Y) (s := ({y} : Set E)) (n := (1 : ℕ)) ω
  | succ k ih =>
      by_cases htop : (iteratedEntranceTime Y y (k + 1)) ω = ⊤
      · simp [htop]
      · have hnot_le_k : ¬ (iteratedEntranceTime Y y (k + 1)) ω ≤ (k : ℕ) := by
          intro hle
          rcases (iteratedEntranceTime_succ_le_iff_existsHitAfter Y y ω k k).1 hle with
            ⟨n, hnτ, hnk, _⟩
          have hk_le_n : ((k : ℕ) : ℕ∞) < n := lt_of_le_of_lt ih hnτ
          have hk_le_n_nat : (k : ℕ) < n := by
            exact_mod_cast hk_le_n
          exact (Nat.not_lt_of_ge hnk) hk_le_n_nat
        have hk_toNat_lt : (k : ℕ) < ENat.toNat ((iteratedEntranceTime Y y (k + 1)) ω) := by
          by_contra hk_toNat
          have htoNat_le : ENat.toNat ((iteratedEntranceTime Y y (k + 1)) ω) ≤ (k : ℕ) :=
            Nat.not_lt.mp hk_toNat
          have hle : (iteratedEntranceTime Y y (k + 1)) ω ≤ (k : ℕ) := by
            rw [← ENat.natCast_toNat htop]
            exact_mod_cast htoNat_le
          exact hnot_le_k hle
        rw [← ENat.natCast_toNat htop]
        exact_mod_cast Nat.succ_le_of_lt hk_toNat_lt

omit [MeasurableSpace Ω] [MeasurableSingletonClass E] in
/-- Every coordinate `Y i` is measurable with respect to the generated
history filtration at any later time `n ≥ i`. -/
private lemma measurable_process_generated
    (Y : ℕ → Ω → E) {i n : ℕ} (hi : i ≤ n) :
    @Measurable Ω E (generatedFiltrationSpace Y n) _ (Y i) := by
  -- Proof comment: the coordinate sigma-algebra at time `i` already appears among the generators
  -- of the history filtration at every later time `n`.
  exact Measurable.of_comap_le <|
    le_iSup_of_le i <| le_iSup_of_le hi le_rfl

omit [MeasurableSpace Ω] in
/-- The state event `{ω | Y i ω = y}` is measurable in every generated
history filtration that already contains time `i`. -/
private lemma measurableSet_stateEvent_generated
    (Y : ℕ → Ω → E) (y : E) {i n : ℕ} (hi : i ≤ n) :
    MeasurableSet[generatedFiltrationSpace Y n] {ω | Y i ω = y} := by
  -- Proof comment: this is the singleton preimage of the coordinate map `Y i` in the generated
  -- history filtration.
  let hYi : @Measurable Ω E (generatedFiltrationSpace Y n) _ (Y i) :=
    measurable_process_generated (Y := Y) hi
  change MeasurableSet[generatedFiltrationSpace Y n] ((Y i) ⁻¹' ({y} : Set E))
  exact hYi (MeasurableSet.singleton y)

/-- The bounded entrance event `{iteratedEntranceTime Y y k ≤ N}` is measurable with
respect to the history sigma-algebra at time `N`. -/
private lemma iteratedEntranceTime_le_measurable_generated
    (Y : ℕ → Ω → E) (y : E) :
    ∀ (k : ℕ+) (N : ℕ),
      MeasurableSet[generatedFiltrationSpace Y N] {ω | (iteratedEntranceTime Y y k) ω ≤ N} := by
  intro k N
  induction k using PNat.recOn generalizing N with
  | one =>
      -- Proof comment: the first entrance time is the singleton hit event, so the bounded event is
      -- a finite union of singleton fibers of the coordinates `Y j` for `j ≤ N`.
      have hEq :
          {ω | (iteratedEntranceTime Y y 1) ω ≤ N} =
            ⋃ j ∈ ((Finset.Icc 1 N : Finset ℕ) : Set ℕ), {ω | Y j ω = y} := by
        ext ω
        simpa [iteratedEntranceTime_one, Set.mem_singleton_iff] using!
          (MeasureTheory.hittingAfter_le_iff
            (u := Y) (s := ({y} : Set E)) (n := 1) (ω := ω) (i := N))
      rw [hEq]
      refine MeasurableSet.biUnion (Set.to_countable _) ?_
      intro j hj
      exact measurableSet_stateEvent_generated
        (Y := Y) y (hi := (Finset.mem_Icc.mp hj).2)
  | succ k ih =>
      let slice : ℕ → Set Ω := fun j =>
        {ω | (iteratedEntranceTime Y y k) ω < j} ∩ {ω | Y j ω = y}
      -- Proof comment: the successor entrance occurs by time `N` exactly when some time
      -- `1 ≤ j ≤ N` is a hit to `y` after the previous entrance.
      have hEq :
          {ω | (iteratedEntranceTime Y y (k + 1)) ω ≤ N} =
            ⋃ j ∈ ((Finset.Icc 1 N : Finset ℕ) : Set ℕ), slice j := by
        ext ω
        constructor
        · intro hω
          rcases (iteratedEntranceTime_succ_le_iff_existsHitAfter Y y ω k N).1 hω with
            ⟨j, hτj, hjN, hjy⟩
          have hj_pos : 0 < j := by
            cases j with
            | zero => simp at hτj
            | succ j => exact Nat.succ_pos j
          exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨Finset.mem_Icc.mpr ⟨hj_pos, hjN⟩,
            ⟨hτj, hjy⟩⟩⟩
        · intro hω
          rcases Set.mem_iUnion.1 hω with ⟨j, hω⟩
          rcases Set.mem_iUnion.1 hω with ⟨hj, hslice⟩
          exact (iteratedEntranceTime_succ_le_iff_existsHitAfter Y y ω k N).2
            ⟨j, hslice.1, (Finset.mem_Icc.mp hj).2, hslice.2⟩
      rw [hEq]
      refine MeasurableSet.biUnion (Set.to_countable _) ?_
      intro j hj
      have hj_le : j ≤ N := (Finset.mem_Icc.mp hj).2
      have hlt_N :
          MeasurableSet[generatedFiltrationSpace Y N] {ω | (iteratedEntranceTime Y y k) ω < j} := by
        cases j with
        | zero =>
            have hj_false : ¬ 0 ∈ (Finset.Icc 1 N : Finset ℕ) := by
              simp
            exact False.elim (hj_false hj)
        | succ j =>
            have hle_j :
                MeasurableSet[generatedFiltrationSpace Y j]
                  {ω | (iteratedEntranceTime Y y k) ω ≤ j} :=
              ih j
            have hle_N :
                MeasurableSet[generatedFiltrationSpace Y N]
                  {ω | (iteratedEntranceTime Y y k) ω ≤ j} := by
              have hmono := generatedFiltrationSpace_mono
                Y (Nat.le_trans (Nat.le_succ j) hj_le)
              exact hmono (s := {ω | (iteratedEntranceTime Y y k) ω ≤ j}) hle_j
            simpa [ENat.lt_natCast_add_one_iff] using hle_N
      exact hlt_N.inter (measurableSet_stateEvent_generated (Y := Y) y (hi := hj_le))

/-- The strict bounded entrance event `{iteratedEntranceTime Y y k < N}` is measurable
with respect to the history sigma-algebra at time `N`. -/
private lemma iteratedEntranceTime_lt_measurable_generated
    (Y : ℕ → Ω → E) (y : E) (k : ℕ+) :
    ∀ N : ℕ,
      MeasurableSet[generatedFiltrationSpace Y N] {ω | (iteratedEntranceTime Y y k) ω < N} := by
  intro N
  cases N with
  | zero =>
      -- Proof comment: no `ℕ∞` value is strictly smaller than `0`.
      simp
  | succ N =>
      -- Proof comment: on `ℕ∞`, strict inequality below `N + 1` is the same as a non-strict bound
      -- by `N`, and that bounded event is already measurable one time step earlier.
      have hle_N :
          MeasurableSet[generatedFiltrationSpace Y (N + 1)] {ω | (iteratedEntranceTime Y y k) ω ≤ N} := by
        have hle_N_base :
            MeasurableSet[generatedFiltrationSpace Y N] {ω | (iteratedEntranceTime Y y k) ω ≤ N} :=
          iteratedEntranceTime_le_measurable_generated (Y := Y) y k N
        have hmono := generatedFiltrationSpace_mono Y (Nat.le_succ N)
        exact hmono (s := {ω | (iteratedEntranceTime Y y k) ω ≤ N}) hle_N_base
      simpa [ENat.lt_natCast_add_one_iff] using hle_N

/-- The exact entrance slice at time `n` for the `k`th entrance into
`y`. -/
private def entranceSlice (Y : ℕ → Ω → E) (y : E) (k : ℕ+) (n : ℕ) : Set Ω :=
  {ω | (iteratedEntranceTime Y y k) ω = n}

/-- Exact entrance slices are measurable in the history sigma-algebra at
their terminal time. -/
private lemma entranceSlice_measurable_generated
    (Y : ℕ → Ω → E) (y : E) (k : ℕ+) (n : ℕ) :
    MeasurableSet[generatedFiltrationSpace Y n] (entranceSlice Y y k n) := by
  -- Proof comment: the exact slice is the bounded event `τ ≤ n` with the earlier strict event
  -- `τ < n` removed.
  have hEq :
      entranceSlice Y y k n =
        {ω | (iteratedEntranceTime Y y k) ω ≤ n} \ {ω | (iteratedEntranceTime Y y k) ω < n} := by
    ext ω
    constructor
    · intro hω
      have hτ : (iteratedEntranceTime Y y k) ω = n := by
        simpa [entranceSlice] using hω
      constructor
      · simp [hτ]
      · simp [hτ]
    · intro hω
      exact by
        simp [entranceSlice, le_antisymm_iff, not_lt] at hω ⊢
        exact hω
  rw [hEq]
  exact
    (iteratedEntranceTime_le_measurable_generated (Y := Y) y k n).diff
      (iteratedEntranceTime_lt_measurable_generated (Y := Y) y k n)

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The exact entrance slice at time `0` is empty. -/
private lemma entranceSlice_zero_eq_empty
    (Y : ℕ → Ω → E) (y : E) (k : ℕ+) :
    entranceSlice Y y k 0 = ∅ := by
  -- Proof comment: the first entrance time starts at `1`, and every successor entrance is built
  -- from a strictly later visit, so no iterated entrance can occur at time `0`.
  ext ω
  constructor
  · intro hω
    have hτ : (iteratedEntranceTime Y y k) ω = 0 := by simpa [entranceSlice] using hω
    cases k using PNat.recOn with
    | one =>
        have hτ1 : hittingAfter Y ({y} : Set E) 1 ω = 0 := by
          simpa [iteratedEntranceTime_one] using! hτ
        have hlt : hittingAfter Y ({y} : Set E) 1 ω < 1 := by
          simp [hτ1]
        rcases (MeasureTheory.hittingAfter_lt_iff
            (u := Y) (s := ({y} : Set E)) (n := 1) (ω := ω) (i := 1)).1 hlt with
          ⟨j, hj_mem, _⟩
        simp at hj_mem
    | succ k =>
        have hle : (iteratedEntranceTime Y y (k + 1)) ω ≤ 0 := by simp [hτ]
        rcases (iteratedEntranceTime_succ_le_iff_existsHitAfter Y y ω k 0).1 hle with
          ⟨n, hτn, hn_le, _⟩
        have hn_zero : n = 0 := Nat.eq_zero_of_le_zero hn_le
        subst hn_zero
        simp at hτn
  · simp

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Every nonzero exact entrance slice forces the process to be at `y`
at the slice time. -/
private lemma entranceSlice_subset_state
    (Y : ℕ → Ω → E) (y : E) (k : ℕ+) (n : ℕ) :
    entranceSlice Y y k (n + 1) ⊆ {ω | Y (n + 1) ω = y} := by
  intro ω hω
  -- Proof comment: if the terminal coordinate were not `y`, then the bounded witness for
  -- `iteratedEntranceTime Y y k ≤ n + 1` would already occur by time `n`, contradicting the exact-slice equality.
  cases k using PNat.recOn with
  | one =>
      by_contra hstate
      have hτ : (iteratedEntranceTime Y y 1) ω = n + 1 := by simpa [entranceSlice] using hω
      have hle : (iteratedEntranceTime Y y 1) ω ≤ n + 1 := by
        simp [hτ]
      have hleHit : hittingAfter Y ({y} : Set E) 1 ω ≤ n + 1 := by
        simpa [iteratedEntranceTime_one] using! hle
      rcases (MeasureTheory.hittingAfter_le_iff
          (u := Y) (s := ({y} : Set E)) (n := 1) (ω := ω) (i := n + 1)).1 hleHit with
        ⟨j, hj_mem, hjy⟩
      have hj_ne_last : j ≠ n + 1 := by
        intro hj
        apply hstate
        simpa [hj, Set.mem_singleton_iff] using hjy
      have hj_le_n : j ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hj_mem.2 hj_ne_last)
      have hleHit_n : hittingAfter Y ({y} : Set E) 1 ω ≤ n := by
        exact (MeasureTheory.hittingAfter_le_iff
          (u := Y) (s := ({y} : Set E)) (n := 1) (ω := ω) (i := n)).2
            ⟨j, ⟨hj_mem.1, hj_le_n⟩, hjy⟩
      have hle_n : (iteratedEntranceTime Y y 1) ω ≤ n := by
        simpa [iteratedEntranceTime_one] using! hleHit_n
      have hcontra : ((n + 1 : ℕ∞) ≤ n) := by simpa [hτ] using hle_n
      have hlt : (n : ℕ∞) < n + 1 := by
        exact_mod_cast Nat.lt_succ_self n
      exact (not_le_of_gt hlt) hcontra
  | succ k =>
      by_contra hstate
      have hτ : (iteratedEntranceTime Y y (k + 1)) ω = n + 1 := by simpa [entranceSlice] using hω
      have hle : (iteratedEntranceTime Y y (k + 1)) ω ≤ n + 1 := by
        simp [hτ]
      rcases (iteratedEntranceTime_succ_le_iff_existsHitAfter Y y ω k (n + 1)).1 hle with
        ⟨m, hmτ, hm_le, hm_state⟩
      have hm_ne_last : m ≠ n + 1 := by
        intro hm
        apply hstate
        simpa [hm] using hm_state
      have hm_le_n : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hm_le hm_ne_last)
      have hle_n : (iteratedEntranceTime Y y (k + 1)) ω ≤ n := by
        exact (iteratedEntranceTime_succ_le_iff_existsHitAfter Y y ω k n).2
          ⟨m, hmτ, hm_le_n, hm_state⟩
      have hcontra : ((n + 1 : ℕ∞) ≤ n) := by simpa [hτ] using hle_n
      have hlt : (n : ℕ∞) < n + 1 := by
        exact_mod_cast Nat.lt_succ_self n
      exact (not_le_of_gt hlt) hcontra

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The finite entrance event is the union of its exact-time slices. -/
private lemma finiteEntranceEvent_eq_iUnion_entranceSlice
    (Y : ℕ → Ω → E) (y : E) (k : ℕ+) :
    {ω | (iteratedEntranceTime Y y k) ω < ⊤} = ⋃ n : ℕ, entranceSlice Y y k n := by
  ext ω
  constructor
  · intro hω
    refine Set.mem_iUnion.2 ⟨ENat.toNat ((iteratedEntranceTime Y y k) ω), ?_⟩
    have hne : (iteratedEntranceTime Y y k) ω ≠ ⊤ := ne_of_lt hω
    simp [entranceSlice, ENat.natCast_toNat hne]
  · intro hω
    rcases Set.mem_iUnion.mp hω with ⟨n, hn⟩
    simp [entranceSlice] at hn
    simp [hn]

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Exact entrance slices for a fixed `k` are pairwise disjoint. -/
private lemma entranceSlice_pairwiseDisjoint
    (Y : ℕ → Ω → E) (y : E) (k : ℕ+) :
    Pairwise fun m n ↦ Disjoint (entranceSlice Y y k m) (entranceSlice Y y k n) := by
  intro m n hmn
  refine Set.disjoint_left.2 ?_
  intro ω hm hn
  simp [entranceSlice] at hm hn
  exact hmn (ENat.natCast_inj.mp (hm.symm.trans hn))

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- On the exact `k`th entrance slice at time `n`, finiteness of the
next entrance is equivalent to one further future hit after time `n`. -/
private lemma entranceSlice_inter_nextEntranceFinite_eq_futureHit
    (k : ℕ+) (n : ℕ) :
    entranceSlice X y k n ∩ {ω | (iteratedEntranceTime X y (k + 1)) ω < ⊤} =
      entranceSlice X y k n ∩ {ω | ∃ m : ℕ, 0 < m ∧ X (n + m) ω = y} := by
  ext ω
  constructor
  · rintro ⟨hSlice, hNext⟩
    have hτ : (iteratedEntranceTime X y k) ω = n := by
      simpa [entranceSlice] using hSlice
    have hnext_ne_top : (iteratedEntranceTime X y (k + 1)) ω ≠ ⊤ := ne_of_lt hNext
    let N : ℕ := ENat.toNat ((iteratedEntranceTime X y (k + 1)) ω)
    have hle : (iteratedEntranceTime X y (k + 1)) ω ≤ N := by
      simp [N, ENat.natCast_toNat hnext_ne_top]
    rcases (iteratedEntranceTime_succ_le_iff_existsHitAfter X y ω k N).1 hle with
      ⟨j, hjτ, _, hjy⟩
    have hj_gt_n : n < j := by
      simpa [hτ] using hjτ
    refine ⟨hSlice, ⟨j - n, Nat.sub_pos_of_lt hj_gt_n, ?_⟩⟩
    simpa [Nat.add_sub_of_le hj_gt_n.le] using hjy
  · rintro ⟨hSlice, ⟨m, hmpos, hmy⟩⟩
    have hτ : (iteratedEntranceTime X y k) ω = n := by
      simpa [entranceSlice] using hSlice
    have hlt : (iteratedEntranceTime X y k) ω < n + m := by
      simpa [hτ] using (show (n : ℕ∞) < n + m by exact_mod_cast Nat.lt_add_of_pos_right hmpos)
    have hle :
        (iteratedEntranceTime X y (k + 1)) ω ≤ n + m := by
      exact (iteratedEntranceTime_succ_le_iff_existsHitAfter X y ω k (n + m)).2
        ⟨n + m, hlt, le_rfl, hmy⟩
    exact ⟨hSlice, lt_of_le_of_lt hle (by simp)⟩

/-- Exact entrance slices are measurable in the ambient sigma-algebra. -/
private lemma entranceSlice_measurable
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (y : E) (k : ℕ+) (n : ℕ) :
    MeasurableSet (entranceSlice X y k n) := by
  have hslice_meas_gen :
      MeasurableSet[generatedFiltrationSpace X n] (entranceSlice X y k n) :=
    entranceSlice_measurable_generated (Y := X) (y := y) (k := k) (n := n)
  exact (generatedFiltrationSpace_le_ambient (X := X)
    (inferInstance : IsMarkovProcessRealization κ P X).measurable_process n) _ hslice_meas_gen

/-- The deterministic future-hit event is measurable in the ambient
sigma-algebra. -/
protected lemma Internal.futureHitEvent_measurable
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (y : E) (n : ℕ) :
    MeasurableSet {ω | ∃ m : ℕ, 0 < m ∧ X (n + m) ω = y} := by
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun m ↦
    (MeasurableSet.const _).inter
      ((inferInstance : IsMarkovProcessRealization κ P X).measurable_process (n + m)
        (MeasurableSet.singleton y))

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The finite entrance event is the union of the nonzero exact
entrance slices. -/
private lemma finiteEntranceEvent_eq_iUnion_succEntranceSlice
    (y : E) (k : ℕ+) :
    {ω | (iteratedEntranceTime X y k) ω < ⊤} = ⋃ n : ℕ, entranceSlice X y k (n + 1) := by
  ext ω
  constructor
  · intro hω
    have hUnion : ω ∈ ⋃ n : ℕ, entranceSlice X y k n := by
      rw [← finiteEntranceEvent_eq_iUnion_entranceSlice (Y := X) (y := y) (k := k)]
      exact hω
    rcases Set.mem_iUnion.1 hUnion with ⟨n, hn⟩
    -- Proof comment: the zero slice is empty, so every finite entrance time lands in a shifted
    -- slice indexed by `n + 1`.
    cases n with
    | zero =>
        have hzero : ω ∈ (∅ : Set Ω) := by
          simp [entranceSlice_zero_eq_empty (Y := X) (y := y) (k := k)] at hn
        simp at hzero
    | succ n =>
        exact Set.mem_iUnion.2 ⟨n, by simpa using hn⟩
  · intro hω
    rw [finiteEntranceEvent_eq_iUnion_entranceSlice (Y := X) (y := y) (k := k)]
    rcases Set.mem_iUnion.1 hω with ⟨n, hn⟩
    exact Set.mem_iUnion.2 ⟨n + 1, hn⟩

/-- On each exact `k`th entrance slice, one more finite entrance
contributes exactly one factor `F(y, y)` to the event mass. -/
private lemma entranceSliceNextFiniteMass_eq_returnProbMul
    {κ : ℕ → Kernel E E}
    [IsMarkovProcessRealization κ P X]
    (x y : E) (k : ℕ+) (n : ℕ) :
    (P x : Measure Ω) (entranceSlice X y k (n + 1) ∩ {ω | (iteratedEntranceTime X y (k + 1)) ω < ⊤}) =
      ENNReal.ofReal ((everHitsProbability P X) y y) * (P x : Measure Ω) (entranceSlice X y k (n + 1)) := by
  -- Proof comment: on the exact slice `τ^k = n + 1`, finiteness of `τ^(k + 1)` is the same as a
  -- deterministic future hit after time `n + 1`, so the restart factor is exactly `F(y, y)`.
  rw [entranceSlice_inter_nextEntranceFinite_eq_futureHit (X := X) (y := y) (k := k) (n := n + 1)]
  exact measure_inter_futureReturn_eq_mul
    (P := P) (X := X) (κ := κ)
    (x := x) (y := y) (A := entranceSlice X y k (n + 1)) (n := n + 1)
    (entranceSlice_measurable_generated (Y := X) (y := y) (k := k) (n := n + 1))
    (entranceSlice_subset_state (Y := X) (y := y) (k := k) (n := n))

/-- The finite masses of successive entrance events satisfy the
geometric recurrence with ratio `F(y, y)`. -/
theorem measure_iteratedEntranceTime_succ_lt_top
    {κ : ℕ → Kernel E E}
    [IsMarkovProcessRealization κ P X]
    (x y : E) (k : ℕ+) :
    (P x : Measure Ω) {ω | (iteratedEntranceTime X y (k + 1)) ω < ⊤} =
      ENNReal.ofReal ((everHitsProbability P X) y y) * (P x : Measure Ω) {ω | (iteratedEntranceTime X y k) ω < ⊤} := by
  let nextSlice : ℕ → Set Ω :=
    fun n ↦ entranceSlice X y k (n + 1) ∩ {ω | (iteratedEntranceTime X y (k + 1)) ω < ⊤}
  have hprev_pairwise :
      Pairwise fun m n ↦ Disjoint (entranceSlice X y k (m + 1)) (entranceSlice X y k (n + 1)) := by
    intro m n hmn
    exact entranceSlice_pairwiseDisjoint (Y := X) (y := y) (k := k) (by simpa using hmn)
  have hnext_pairwise :
      Pairwise fun m n ↦ Disjoint (nextSlice m) (nextSlice n) := by
    intro m n hmn
    refine Set.disjoint_left.2 ?_
    intro ω hm hn
    exact Set.disjoint_left.1 (hprev_pairwise hmn) hm.1 hn.1
  have hprev_meas :
      ∀ n : ℕ, MeasurableSet (entranceSlice X y k (n + 1)) := by
    intro n
    exact entranceSlice_measurable (κ := κ) (P := P) (X := X) y k (n + 1)
  have hnext_meas : ∀ n : ℕ, MeasurableSet (nextSlice n) := by
    intro n
    -- Proof comment: the shifted slice is measurable, and the next-entrance event rewrites to a
    -- measurable deterministic future-hit event.
    rw [show nextSlice n =
        entranceSlice X y k (n + 1) ∩ {ω | ∃ m : ℕ, 0 < m ∧ X (n + 1 + m) ω = y} by
      simpa [nextSlice] using
        (entranceSlice_inter_nextEntranceFinite_eq_futureHit
          (X := X) (y := y) (k := k) (n := n + 1))]
    exact (hprev_meas n).inter
      (Internal.futureHitEvent_measurable (κ := κ) (P := P) (X := X) y (n + 1))
  have hnext_union :
      {ω | (iteratedEntranceTime X y (k + 1)) ω < ⊤} = ⋃ n : ℕ, nextSlice n := by
    ext ω
    constructor
    · intro hω
      have hprev_finite : (iteratedEntranceTime X y k) ω < ⊤ := by
        let N : ℕ := ENat.toNat ((iteratedEntranceTime X y (k + 1)) ω)
        have hnext_ne_top : (iteratedEntranceTime X y (k + 1)) ω ≠ ⊤ := ne_of_lt hω
        have hle : (iteratedEntranceTime X y (k + 1)) ω ≤ N := by
          simp [N, ENat.natCast_toNat hnext_ne_top]
        rcases (iteratedEntranceTime_succ_le_iff_existsHitAfter X y ω k N).1 hle with
          ⟨j, hjτ, _, _⟩
        exact lt_of_lt_of_le hjτ le_top
      have hprev_mem : ω ∈ ⋃ n : ℕ, entranceSlice X y k (n + 1) := by
        rw [← finiteEntranceEvent_eq_iUnion_succEntranceSlice (X := X) (y := y) (k := k)]
        exact hprev_finite
      rcases Set.mem_iUnion.1 hprev_mem with ⟨n, hn⟩
      exact Set.mem_iUnion.2 ⟨n, ⟨hn, hω⟩⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨n, hn⟩
      exact hn.2
  -- Proof comment: reassemble the disjoint shifted slices, factor out the constant restart
  -- probability, and recover the previous finite entrance mass.
  calc
    (P x : Measure Ω) {ω | (iteratedEntranceTime X y (k + 1)) ω < ⊤} =
        (P x : Measure Ω) (⋃ n : ℕ, nextSlice n) := by
          rw [hnext_union]
    _ = ∑' n : ℕ, (P x : Measure Ω) (nextSlice n) := by
          exact MeasureTheory.measure_iUnion hnext_pairwise hnext_meas
    _ = ∑' n : ℕ, ENNReal.ofReal ((everHitsProbability P X) y y) * (P x : Measure Ω) (entranceSlice X y k (n + 1)) := by
          refine tsum_congr fun n ↦ ?_
          simpa [nextSlice] using
            entranceSliceNextFiniteMass_eq_returnProbMul
              (P := P) (X := X) (κ := κ) x y k n
    _ = ENNReal.ofReal ((everHitsProbability P X) y y) *
          ∑' n : ℕ, (P x : Measure Ω) (entranceSlice X y k (n + 1)) := by
            rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((everHitsProbability P X) y y) *
          (P x : Measure Ω) (⋃ n : ℕ, entranceSlice X y k (n + 1)) := by
            congr 1
            symm
            exact MeasureTheory.measure_iUnion hprev_pairwise hprev_meas
    _ = ENNReal.ofReal ((everHitsProbability P X) y y) * (P x : Measure Ω) {ω | (iteratedEntranceTime X y k) ω < ⊤} := by
          rw [finiteEntranceEvent_eq_iUnion_succEntranceSlice (X := X) (y := y) (k := k)]

/-- For a discrete-time Markov process realization, the probability under `P x`
that the `k`th entrance time into `y` is finite is the first-entrance probability from `x` to
`y` times the `(k - 1)`st power of the return probability from `y` to itself. Only strictly positive visit times are counted. -/
theorem probReal_iteratedEntranceTime_lt_top
    [IsMarkovProcessRealization κ P X]
    (x y : E) (k : ℕ+) :
    (P x : Measure Ω).real {ω | (iteratedEntranceTime X y k) ω < ⊤} =
      (everHitsProbability P X) x y * (everHitsProbability P X) y y ^ k.natPred := by
  -- Route correction: the source proof phrases the induction at the random time `τ_y^(k-1)`,
  -- but the current realization API only exposes deterministic-time conditioning. The proof
  -- therefore runs through the exact-slice ENNReal recurrence proved just above.
  induction k using PNat.recOn with
  | one =>
      -- Proof comment: the first entrance event is exactly the defining event for `F(x, y)`.
      have hOnePred : (1 : ℕ+).natPred = 0 := by
        rfl
      have hEq :
          {ω | (iteratedEntranceTime X y 1) ω < ⊤} = {ω | ∃ n : ℕ, 0 < n ∧ X n ω = y} := by
        ext ω
        simpa [iteratedEntranceTime_one] using! (hittingAfter_singleton_lt_top_iff X y ω)
      calc
        (P x : Measure Ω).real {ω | (iteratedEntranceTime X y 1) ω < ⊤} = (everHitsProbability P X) x y := by
          rw [hEq, everHitsProbability_def]
        _ = (everHitsProbability P X) x y * (everHitsProbability P X) y y ^ (1 : ℕ+).natPred := by
          simp [hOnePred]
  | succ k ih =>
      have hFy_nonneg : 0 ≤ (everHitsProbability P X) y y := by
        rw [everHitsProbability_def]
        exact MeasureTheory.measureReal_nonneg
      have hstep_real :
          (P x : Measure Ω).real {ω | (iteratedEntranceTime X y (k + 1)) ω < ⊤} =
            (everHitsProbability P X) y y * (P x : Measure Ω).real {ω | (iteratedEntranceTime X y k) ω < ⊤} := by
        -- Proof comment: convert the ENNReal recurrence to reals once, using finiteness of all
        -- event masses under a probability measure.
        have hstep :=
          congrArg ENNReal.toReal
            (measure_iteratedEntranceTime_succ_lt_top
              (κ := κ) (P := P) (X := X) (x := x) (y := y) (k := k))
        simpa [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hFy_nonneg,
          measure_ne_top _ _, mul_assoc, mul_left_comm, mul_comm] using hstep
      -- Proof comment: the recurrence adds one more factor of the return probability `F(y, y)`.
      calc
        (P x : Measure Ω).real {ω | (iteratedEntranceTime X y (k + 1)) ω < ⊤} =
            (everHitsProbability P X) y y * (P x : Measure Ω).real {ω | (iteratedEntranceTime X y k) ω < ⊤} := hstep_real
        _ = (everHitsProbability P X) y y * ((everHitsProbability P X) x y * (everHitsProbability P X) y y ^ k.natPred) := by
              rw [ih]
        _ = (everHitsProbability P X) x y *
              ((everHitsProbability P X) y y ^ k.natPred * (everHitsProbability P X) y y) := by
              ac_rfl
        _ = (everHitsProbability P X) x y * (everHitsProbability P X) y y ^ (k.natPred + 1) := by
              exact congrArg
                (fun t : ℝ ↦ (everHitsProbability P X) x y * t)
                (pow_succ ((everHitsProbability P X) y y) k.natPred).symm
        _ = (everHitsProbability P X) x y * (everHitsProbability P X) y y ^ (k : ℕ) := by
              rw [PNat.natPred_add_one]
        _ = (everHitsProbability P X) x y * (everHitsProbability P X) y y ^ (k + 1).natPred := by
              rw [PNat.add_one, Nat.natPred_succPNat]

section PositiveVisitCount

open scoped Classical ENNReal BigOperators

/-- The pathwise positive visit times of `ω` at the state `x`. -/
private def positiveVisitSet (Y : ℕ → Ω → E) (x : E) (ω : Ω) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ Y n ω = x}

/-- `prefixHasIteratedReturn x k m f` records `k` strictly positive
visits to `x` inside the finite prefix `f : Fin m → E`. -/
private def prefixHasIteratedReturn (x : E) : ℕ+ → ∀ m : ℕ, (Fin m → E) → Prop :=
  fun k =>
    PNat.recOn k
      (fun m f => ∃ i : Fin m, 0 < (i : ℕ) ∧ f i = x)
      (fun _ ih m f =>
        ∃ i : Fin m, 0 < (i : ℕ) ∧ f i = x ∧
          ih i (fun j : Fin i ↦ f ⟨j, Nat.lt_trans j.2 i.2⟩))

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The first positive return in a prefix is just one positive index
carrying the value `x`. -/
private lemma prefixHasIteratedReturn_one_iff
    (x : E) (m : ℕ) (f : Fin m → E) :
    prefixHasIteratedReturn x 1 m f ↔ ∃ i : Fin m, 0 < (i : ℕ) ∧ f i = x := by
  simp [prefixHasIteratedReturn]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The successor prefix-return predicate peels off the last positive
return and recurses on the earlier prefix. -/
private lemma prefixHasIteratedReturn_succ_iff
    (x : E) (k : ℕ+) (m : ℕ) (f : Fin m → E) :
    prefixHasIteratedReturn x (k + 1) m f ↔
      ∃ i : Fin m, 0 < (i : ℕ) ∧ f i = x ∧
        prefixHasIteratedReturn x k i (fun j : Fin i ↦ f ⟨j, Nat.lt_trans j.2 i.2⟩) := by
  simp [prefixHasIteratedReturn]

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The bounded event `τ_[Y,x]^k < m` is equivalent to the recursive
finite-prefix predicate on the first `m` coordinates of the path. -/
private lemma iteratedEntranceTime_lt_iff_prefixHasIteratedReturn
    (Y : ℕ → Ω → E) (x : E) (ω : Ω) :
    ∀ (k : ℕ+) (m : ℕ),
      (iteratedEntranceTime Y x k) ω < m ↔
        prefixHasIteratedReturn x k m (fun i : Fin m ↦ Y i ω) := by
  intro k
  induction k using PNat.recOn with
  | one =>
      intro m
      cases m with
      | zero =>
          constructor
          · intro h
            simp at h
          · intro h
            rcases h with ⟨i, _, _⟩
            exact Fin.elim0 i
      | succ m =>
          constructor
          · intro h
            have hhit :
                hittingAfter Y ({x} : Set E) 1 ω < ↑(m + 1) := by
              simpa only [iteratedEntranceTime_one] using! h
            rcases (MeasureTheory.hittingAfter_lt_iff
              (u := Y) (s := ({x} : Set E)) (n := 1) (ω := ω) (i := m + 1)).1 hhit with
              ⟨n, hn_mem, hn_eq⟩
            exact (prefixHasIteratedReturn_one_iff x (m + 1) (fun i : Fin (m + 1) ↦ Y i ω)).2
              ⟨⟨n, hn_mem.2⟩, Nat.succ_le_iff.mp hn_mem.1,
                by simpa [Set.mem_singleton_iff] using hn_eq⟩
          · intro h
            rcases (prefixHasIteratedReturn_one_iff x (m + 1) (fun i : Fin (m + 1) ↦ Y i ω)).1 h with
              ⟨i, hi_pos, hi_eq⟩
            have hhit :
                hittingAfter Y ({x} : Set E) 1 ω < ↑(m + 1) := by
              exact (MeasureTheory.hittingAfter_lt_iff
                (u := Y) (s := ({x} : Set E)) (n := 1) (ω := ω) (i := m + 1)).2
                ⟨i, ⟨Nat.succ_le_of_lt hi_pos, i.2⟩, by simpa [Set.mem_singleton_iff] using hi_eq⟩
            simpa only [iteratedEntranceTime_one] using! hhit
  | succ k ih =>
      intro m
      cases m with
      | zero =>
          constructor
          · intro h
            simp at h
          · intro h
            rcases (prefixHasIteratedReturn_succ_iff x k 0 (fun i : Fin 0 ↦ Y i ω)).1 h with
              ⟨i, _, _, _⟩
            exact Fin.elim0 i
      | succ m =>
          have hbound :
              (iteratedEntranceTime Y x (k + 1)) ω < ↑(m + 1) ↔ (iteratedEntranceTime Y x (k + 1)) ω ≤ m := by
            simpa using
              (ENat.lt_natCast_add_one_iff (m := (iteratedEntranceTime Y x (k + 1)) ω) (n := m))
          constructor
          · intro h
            have hle : (iteratedEntranceTime Y x (k + 1)) ω ≤ m := hbound.mp h
            rcases (iteratedEntranceTime_succ_le_iff_existsHitAfter
              (Y := Y) (y := x) (ω := ω) (k := k) (N := m)).1 hle with
              ⟨n, hτn, hn_le, hn_eq⟩
            have hn_pos : 0 < n := by
              by_contra hn_zero
              have hn_eq_zero : n = 0 := Nat.eq_zero_of_not_pos hn_zero
              have : ¬ (iteratedEntranceTime Y x k) ω < (0 : ℕ) := by simp
              exact this (by simp [hn_eq_zero] at hτn)
            exact (prefixHasIteratedReturn_succ_iff x k (m + 1)
              (fun i : Fin (m + 1) ↦ Y i ω)).2
              ⟨⟨n, Nat.lt_succ_iff.mpr hn_le⟩, by simpa using hn_pos,
                by simpa using hn_eq,
                (ih n).1 hτn⟩
          · intro h
            rcases (prefixHasIteratedReturn_succ_iff x k (m + 1)
              (fun i : Fin (m + 1) ↦ Y i ω)).1 h with
              ⟨i, hi_pos, hi_eq, hi_prefix⟩
            have hle : (iteratedEntranceTime Y x (k + 1)) ω ≤ m := by
              exact (iteratedEntranceTime_succ_le_iff_existsHitAfter
                (Y := Y) (y := x) (ω := ω) (k := k) (N := m)).2
                ⟨i, (ih i).2 hi_prefix, Nat.le_of_lt_succ i.2, by simpa using hi_eq⟩
            exact hbound.mpr hle

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The recursive finite-prefix witness forces at least the
corresponding number of positive visits in that prefix. -/
private lemma prefixHasIteratedReturn_le_card
    (x : E) :
    ∀ {k : ℕ+} {m : ℕ} {f : Fin m → E},
      prefixHasIteratedReturn x k m f →
        (k : ℕ) ≤ (Finset.univ.filter fun i : Fin m ↦ 0 < (i : ℕ) ∧ f i = x).card := by
  intro k
  induction k using PNat.recOn with
  | one =>
      intro m f h
      rcases (prefixHasIteratedReturn_one_iff x m f).1 h with ⟨i, hi_pos, hi_eq⟩
      have hone : 1 ≤ (Finset.univ.filter fun j : Fin m ↦ 0 < (j : ℕ) ∧ f j = x).card := by
        rw [Finset.one_le_card]
        exact ⟨i, by simp [hi_pos, hi_eq]⟩
      simpa using hone
  | succ k ih =>
      intro m f h
      rcases (prefixHasIteratedReturn_succ_iff x k m f).1 h with ⟨i, hi_pos, hi_eq, hi_prefix⟩
      let s : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ 0 < (j : ℕ) ∧ f j = x
      let t : Finset (Fin i) := Finset.univ.filter fun j : Fin i ↦
        0 < (j : ℕ) ∧ f ⟨j, Nat.lt_trans j.2 i.2⟩ = x
      have hi_mem : i ∈ s := by
        simp [s, hi_pos, hi_eq]
      have hk_le_t : (k : ℕ) ≤ t.card := ih hi_prefix
      have ht_le_erase : t.card ≤ (s.erase i).card := by
        refine Finset.card_le_card_of_injOn
          (fun j : Fin i ↦ (⟨(j : ℕ), Nat.lt_trans j.2 i.2⟩ : Fin m)) ?_ ?_
        · intro j hj
          have hj_props : 0 < (j : ℕ) ∧ f ⟨j, Nat.lt_trans j.2 i.2⟩ = x := by
            simpa [t] using hj
          refine Finset.mem_erase.2 ⟨?_, ?_⟩
          · intro hji
            exact (ne_of_lt j.2) (Fin.ext_iff.mp hji)
          · simp [s, hj_props]
        · intro a₁ ha₁ b hb hEq
          exact Fin.ext (congrArg (fun z : Fin m ↦ (z : ℕ)) hEq)
      have hk_le_erase : (k : ℕ) ≤ (s.erase i).card := le_trans hk_le_t ht_le_erase
      have hs_card : (s.erase i).card + 1 = s.card := Finset.card_erase_add_one hi_mem
      have hs_succ : (k : ℕ) + 1 ≤ s.card := by
        rw [← hs_card]
        exact Nat.succ_le_succ hk_le_erase
      simpa [s] using hs_succ

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- A prefix with at least `k` positive visits already carries the
recursive witness for the `k`th iterated return. -/
private lemma prefixHasIteratedReturn_of_le_card
    (x : E) :
    ∀ {k : ℕ+} {m : ℕ} {f : Fin m → E},
      (k : ℕ) ≤ (Finset.univ.filter fun i : Fin m ↦ 0 < (i : ℕ) ∧ f i = x).card →
        prefixHasIteratedReturn x k m f := by
  intro k
  induction k using PNat.recOn with
  | one =>
      intro m f h
      have h' : 1 ≤ (Finset.univ.filter fun i : Fin m ↦ 0 < (i : ℕ) ∧ f i = x).card := by
        simpa using h
      rw [Finset.one_le_card] at h'
      rcases h' with ⟨i, hi_mem⟩
      have hi_props : 0 < (i : ℕ) ∧ f i = x := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi_mem
      exact (prefixHasIteratedReturn_one_iff x m f).2 ⟨i, hi_props.1, hi_props.2⟩
  | succ k ih =>
      intro m f h
      let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < (i : ℕ) ∧ f i = x
      have hs_card_pos : 0 < s.card := by
        have hk_pos : 0 < ((k + 1 : ℕ+) : ℕ) := PNat.pos (k + 1)
        exact lt_of_lt_of_le hk_pos (by simpa [s] using h)
      have hs_nonempty : s.Nonempty := Finset.card_pos.mp hs_card_pos
      let i : Fin m := s.max' hs_nonempty
      have hi_mem : i ∈ s := Finset.max'_mem s hs_nonempty
      have hi_props : 0 < (i : ℕ) ∧ f i = x := by
        simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hi_mem
      let toInitialSegment : Fin m → Fin i :=
        fun j ↦ if hj : (j : ℕ) < i then ⟨(j : ℕ), hj⟩ else ⟨0, hi_props.1⟩
      let t : Finset (Fin i) := Finset.univ.filter fun j : Fin i ↦
        0 < (j : ℕ) ∧ f ⟨j, Nat.lt_trans j.2 i.2⟩ = x
      have hk_le_erase : (k : ℕ) ≤ (s.erase i).card := by
        have hk_succ : (k : ℕ) + 1 ≤ s.card := by
          simpa [s, Nat.succ_eq_add_one] using h
        have hs_card : (s.erase i).card + 1 = s.card := Finset.card_erase_add_one hi_mem
        have hk_succ' : Nat.succ (k : ℕ) ≤ Nat.succ (s.erase i).card := by
          simpa [hs_card, Nat.succ_eq_add_one] using hk_succ
        exact Nat.succ_le_succ_iff.mp hk_succ'
      have herase_le_t : (s.erase i).card ≤ t.card := by
        refine Finset.card_le_card_of_injOn toInitialSegment ?_ ?_
        · intro j hj
          have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj_mem : j ∈ s := (Finset.mem_erase.mp hj).2
          have hj_props : 0 < (j : ℕ) ∧ f j = x := by
            simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hj_mem
          have hj_le : j ≤ i := Finset.le_max' s j hj_mem
          have hj_lt : (j : ℕ) < i := by
            exact show (j : ℕ) < (i : ℕ) from
              lt_of_le_of_ne hj_le (fun hji ↦ hj_ne (Fin.ext hji))
          have hsegment : toInitialSegment j = ⟨(j : ℕ), hj_lt⟩ := by
            have hji : (j : ℕ) < i := hj_lt
            change
              (if h : (j : ℕ) < i then (⟨(j : ℕ), h⟩ : Fin i) else ⟨0, hi_props.1⟩) =
                ⟨(j : ℕ), hj_lt⟩
            rw [dite_eq_left hji]
          simp [t, hsegment, hj_props]
        · intro a₁ ha₁ b hb hEq
          have ha_ne : a₁ ≠ i := (Finset.mem_erase.mp ha₁).1
          have hb_ne : b ≠ i := (Finset.mem_erase.mp hb).1
          have ha_mem : a₁ ∈ s := (Finset.mem_erase.mp ha₁).2
          have hb_mem : b ∈ s := (Finset.mem_erase.mp hb).2
          have ha_le : a₁ ≤ i := Finset.le_max' s a₁ ha_mem
          have hb_le : b ≤ i := Finset.le_max' s b hb_mem
          have ha_lt : (a₁ : ℕ) < i := by
            exact show (a₁ : ℕ) < (i : ℕ) from
              lt_of_le_of_ne ha_le (fun hai ↦ ha_ne (Fin.ext hai))
          have hb_lt : (b : ℕ) < i := by
            exact show (b : ℕ) < (i : ℕ) from
              lt_of_le_of_ne hb_le (fun hbi ↦ hb_ne (Fin.ext hbi))
          have ha_seg : toInitialSegment a₁ = ⟨(a₁ : ℕ), ha_lt⟩ := by
            have ha' : (a₁ : ℕ) < i := ha_lt
            change
              (if h : (a₁ : ℕ) < i then (⟨(a₁ : ℕ), h⟩ : Fin i) else ⟨0, hi_props.1⟩) =
                ⟨(a₁ : ℕ), ha_lt⟩
            rw [dite_eq_left ha']
          have hb_seg : toInitialSegment b = ⟨(b : ℕ), hb_lt⟩ := by
            have hb' : (b : ℕ) < i := hb_lt
            change
              (if h : (b : ℕ) < i then (⟨(b : ℕ), h⟩ : Fin i) else ⟨0, hi_props.1⟩) =
                ⟨(b : ℕ), hb_lt⟩
            rw [dite_eq_left hb']
          have himage_eq : (⟨(a₁ : ℕ), ha_lt⟩ : Fin i) = ⟨(b : ℕ), hb_lt⟩ := by
            calc
              (⟨(a₁ : ℕ), ha_lt⟩ : Fin i) = toInitialSegment a₁ := by
                simpa using ha_seg.symm
              _ = toInitialSegment b := hEq
              _ = (⟨(b : ℕ), hb_lt⟩ : Fin i) := by
                simpa using hb_seg
          exact Fin.ext (congrArg (fun z : Fin i ↦ (z : ℕ)) himage_eq)
      have hk_le_t : (k : ℕ) ≤ t.card := le_trans hk_le_erase herase_le_t
      exact (prefixHasIteratedReturn_succ_iff x k m f).2 ⟨i, hi_props.1, hi_props.2, ih hk_le_t⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The recursive finite-prefix predicate is equivalent to the
corresponding prefix visit-count lower bound. -/
private lemma prefixHasIteratedReturn_iff_prefixVisitCountAtLeast
    (x : E) {k : ℕ+} {m : ℕ} {f : Fin m → E} :
    prefixHasIteratedReturn x k m f ↔
      (k : ℕ) ≤ (Finset.univ.filter fun i : Fin m ↦ 0 < (i : ℕ) ∧ f i = x).card := by
  constructor
  · exact prefixHasIteratedReturn_le_card x
  · exact prefixHasIteratedReturn_of_le_card x

omit [MeasurableSpace Ω] in
/-- The event `τ_[Y,x]^k < m` is equivalent to having at least `k`
positive visits to `x` in the first `m` coordinates of the path. -/
private lemma iteratedEntranceTime_lt_iff_prefixVisitCountAtLeast
    (Y : ℕ → Ω → E) (x : E) (ω : Ω) :
    ∀ (k : ℕ+) (m : ℕ),
      (iteratedEntranceTime Y x k) ω < m ↔
        (k : ℕ) ≤ (Finset.univ.filter fun i : Fin m ↦ 0 < (i : ℕ) ∧ Y i ω = x).card
  | k, m => by
      -- Proof comment: normalize the recursive prefix witness to a plain cardinality statement.
      rw [iteratedEntranceTime_lt_iff_prefixHasIteratedReturn,
        prefixHasIteratedReturn_iff_prefixVisitCountAtLeast]

/-- The event `τ_[Y,x]^k ≤ N` is equivalent to having at least `k`
positive visits to `x` in the first `N + 1` coordinates of the path. -/
private lemma iteratedEntranceTime_le_iff_prefixVisitCountAtLeast
    (Y : ℕ → Ω → E) (x : E) (ω : Ω) :
    ∀ (k : ℕ+) (N : ℕ),
      (iteratedEntranceTime Y x k) ω ≤ N ↔
        (k : ℕ) ≤
          (Finset.univ.filter fun i : Fin (N + 1) ↦ 0 < (i : ℕ) ∧ Y i ω = x).card
  | k, N => by
      have hbound :
          (iteratedEntranceTime Y x k) ω ≤ N ↔ (iteratedEntranceTime Y x k) ω < N + 1 := by
        simpa using
          (ENat.lt_natCast_add_one_iff (m := (iteratedEntranceTime Y x k) ω) (n := N)).symm
      constructor
      · intro h
        exact (iteratedEntranceTime_lt_iff_prefixVisitCountAtLeast Y x ω k (N + 1)).1
          (hbound.mp h)
      · intro h
        exact hbound.mpr
          ((iteratedEntranceTime_lt_iff_prefixVisitCountAtLeast Y x ω k (N + 1)).2 h)

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Every bounded prefix count of visits to `x` injects into the full
set of positive visit times, so its cardinality is bounded by the total positive-visit encard. -/
private lemma prefixHitCount_le_positiveVisitEncard
    (Y : ℕ → Ω → E) (x : E) (ω : Ω) (N : ℕ) :
    ((Finset.univ.filter fun i : Fin (N + 1) ↦ 0 < (i : ℕ) ∧ Y i ω = x).card : ℕ∞) ≤
      (positiveVisitSet Y x ω).encard := by
  classical
  let s : Set (Fin (N + 1)) := {i : Fin (N + 1) | 0 < (i : ℕ) ∧ Y i ω = x}
  have hs_subset : (fun i : Fin (N + 1) ↦ (i : ℕ)) '' s ⊆ positiveVisitSet Y x ω := by
    intro n hn
    rcases hn with ⟨i, hi, rfl⟩
    exact ⟨Nat.succ_le_of_lt hi.1, hi.2⟩
  -- Proof comment: compare the filtered prefix with its image inside the full positive-visit set.
  calc
    ((Finset.univ.filter fun i : Fin (N + 1) ↦ 0 < (i : ℕ) ∧ Y i ω = x).card : ℕ∞)
        = s.encard := by
          calc
            ((Finset.univ.filter fun i : Fin (N + 1) ↦ 0 < (i : ℕ) ∧ Y i ω = x).card : ℕ∞)
                = s.toFinset.card := by
                    simp [s]
            _ = s.encard := by
                    symm
                    exact Set.encard_eq_coe_toFinset_card s
    _ = ((fun i : Fin (N + 1) ↦ (i : ℕ)) '' s).encard := by
      symm
      exact Fin.val_injective.encard_image s
    _ ≤ (positiveVisitSet Y x ω).encard := Set.encard_mono hs_subset

/-- Among positive integers, exactly `m` indices satisfy `k ≤ m`. -/
private lemma count_pnat_le_eq (m : ℕ) :
    @Measure.count ℕ+ ⊤ {k : ℕ+ | (k : ℕ) ≤ m} = m := by
  let s : Set ℕ+ := {k : ℕ+ | (k : ℕ) ≤ m}
  have himage : Equiv.pnatEquivNat '' s = {n : ℕ | n < m} := by
    ext n
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k.natPred + 1 ≤ m := by
        simpa [s, PNat.natPred_add_one] using hk
      exact lt_of_lt_of_le (Nat.lt_succ_self k.natPred) hk'
    · intro hn
      refine ⟨n.succPNat, ?_, by simp [Equiv.pnatEquivNat]⟩
      simpa [s] using Nat.succ_le_of_lt hn
  -- Proof comment: transport the positive-natural counting problem to the usual range `0, ..., m-1`.
  calc
    @Measure.count ℕ+ ⊤ s = (s.encard : ℝ≥0∞) :=
      @Measure.count_apply ℕ+ ⊤ s (by trivial)
    _ = ((Equiv.pnatEquivNat '' s).encard : ℝ≥0∞) := by
      rw [Equiv.pnatEquivNat.injective.encard_image]
    _ = (m : ℝ≥0∞) := by
      rw [himage, Set.Nat.encard_range]
      simp

/-- Counting positive integers bounded by an `ℕ∞` value recovers that
bound. -/
private lemma count_pnat_le_enat_eq (t : ℕ∞) :
    @Measure.count ℕ+ ⊤ {k : ℕ+ | (k : ℕ∞) ≤ t} = t := by
  by_cases ht : t = ⊤
  · subst ht
    simp only [le_top, Set.ofPred_true, Measure.count_univ, ENat.card_eq_top_of_infinite]
  · -- Proof comment: in the finite case, replace the `ℕ∞` bound by `ENat.toNat t`.
    calc
      @Measure.count ℕ+ ⊤ {k : ℕ+ | (k : ℕ∞) ≤ t}
        = @Measure.count ℕ+ ⊤ {k : ℕ+ | (k : ℕ) ≤ ENat.toNat t} := by
            congr 1
            ext k
            constructor
            · intro hk
              simpa using ENat.toNat_le_toNat hk ht
            · intro hk
              have hk' : ((k : ℕ) : ℕ∞) ≤ (ENat.toNat t : ℕ∞) := by
                exact (ENat.natCast_le_natCast).2 hk
              simpa [ENat.natCast_toNat ht] using hk'
      _ = ENat.toNat t := by
            simpa using count_pnat_le_eq (ENat.toNat t)
      _ = (t : ℝ≥0∞) := by
            exact_mod_cast ENat.natCast_toNat ht

/-- A finite iterated entrance time is equivalent to having at least
`k` positive visits to `x`; the right-hand side is expressed through the full positive-visit
encard. -/
private lemma iteratedEntranceTime_lt_top_iff_le_positiveVisitEncard
    (Y : ℕ → Ω → E) (x : E) (ω : Ω) (k : ℕ+) :
    (iteratedEntranceTime Y x k) ω < ⊤ ↔ (k : ℕ∞) ≤ (positiveVisitSet Y x ω).encard := by
  constructor
  · intro hτ
    let N : ℕ := ENat.toNat ((iteratedEntranceTime Y x k) ω)
    have hτ_ne_top : (iteratedEntranceTime Y x k) ω ≠ ⊤ := ne_of_lt hτ
    have hτ_le : (iteratedEntranceTime Y x k) ω ≤ N := by
      simp [N, ENat.natCast_toNat hτ_ne_top]
    have hk_le_prefix :
        (k : ℕ∞) ≤
          ((Finset.univ.filter fun i : Fin (N + 1) ↦ 0 < (i : ℕ) ∧ Y i ω = x).card : ℕ∞) := by
      exact_mod_cast (iteratedEntranceTime_le_iff_prefixVisitCountAtLeast Y x ω k N).1 hτ_le
    -- Proof comment: a finite entrance time gives a bounded prefix with enough positive visits.
    exact hk_le_prefix.trans (prefixHitCount_le_positiveVisitEncard Y x ω N)
  · intro hk
    obtain ⟨t, ht_subset, ht_card⟩ :=
      Set.exists_subset_encard_eq (s := positiveVisitSet Y x ω) hk
    have ht_finite : t.Finite := Set.finite_of_encard_eq_coe (by simpa using ht_card)
    let tfin : Finset ℕ := ht_finite.toFinset
    have htfin_card_enat : (tfin.card : ℕ∞) = (k : ℕ∞) := by
      rw [← ht_finite.encard_eq_coe_toFinset_card]
      simpa [tfin] using ht_card
    have htfin_card : tfin.card = (k : ℕ) := ENat.natCast_inj.mp htfin_card_enat
    have htfin_nonempty : tfin.Nonempty := by
      apply Finset.card_pos.mp
      rw [htfin_card]
      exact k.2
    let N : ℕ := tfin.max' htfin_nonempty
    let toPrefix : ℕ → Fin (N + 1) :=
      fun n ↦
        if hn : n ∈ tfin then
          ⟨n, Nat.lt_succ_of_le (Finset.le_max' tfin n hn)⟩
        else 0
    have hk_le_prefix :
        (k : ℕ) ≤ (Finset.univ.filter fun i : Fin (N + 1) ↦ 0 < (i : ℕ) ∧ Y i ω = x).card := by
      have hcard_le :
          tfin.card ≤ (Finset.univ.filter fun i : Fin (N + 1) ↦ 0 < (i : ℕ) ∧ Y i ω = x).card := by
        refine Finset.card_le_card_of_injOn toPrefix ?_ ?_
        · intro n hn
          have hn_t : n ∈ t := by
            simpa [tfin] using hn
          have hn_props : 1 ≤ n ∧ Y n ω = x := ht_subset hn_t
          have htoPrefix : toPrefix n = ⟨n, Nat.lt_succ_of_le (Finset.le_max' tfin n hn)⟩ := by
            by_cases hmem : n ∈ tfin
            · simp [toPrefix, hmem]
            · exact (hmem hn).elim
          have hprefix_val : ((toPrefix n : Fin (N + 1)) : ℕ) = n := by
            rw [htoPrefix]
          have hpos : 0 < ((toPrefix n : Fin (N + 1)) : ℕ) := by
            simpa [hprefix_val] using Nat.succ_le_iff.mp hn_props.1
          have hstate : Y (toPrefix n) ω = x := by
            simpa [hprefix_val] using hn_props.2
          refine Finset.mem_filter.mpr ?_
          refine ⟨by simp, ?_⟩
          exact ⟨show (0 : Fin (N + 1)) < toPrefix n from hpos, hstate⟩
        · intro n₁ hn₁ n₂ hn₂ hEq
          have hvals :
              ((toPrefix n₁ : Fin (N + 1)) : ℕ) = ((toPrefix n₂ : Fin (N + 1)) : ℕ) := by
            exact congrArg (fun i : Fin (N + 1) ↦ (i : ℕ)) hEq
          have hn₁_val : ((toPrefix n₁ : Fin (N + 1)) : ℕ) = n₁ := by
            have htoPrefix :
                toPrefix n₁ = ⟨n₁, Nat.lt_succ_of_le (Finset.le_max' tfin n₁ hn₁)⟩ := by
              by_cases hmem : n₁ ∈ tfin
              · simp [toPrefix, hmem]
              · exact (hmem hn₁).elim
            rw [htoPrefix]
          have hn₂_val : ((toPrefix n₂ : Fin (N + 1)) : ℕ) = n₂ := by
            have htoPrefix :
                toPrefix n₂ = ⟨n₂, Nat.lt_succ_of_le (Finset.le_max' tfin n₂ hn₂)⟩ := by
              by_cases hmem : n₂ ∈ tfin
              · simp [toPrefix, hmem]
              · exact (hmem hn₂).elim
            rw [htoPrefix]
          calc
            n₁ = ((toPrefix n₁ : Fin (N + 1)) : ℕ) := hn₁_val.symm
            _ = ((toPrefix n₂ : Fin (N + 1)) : ℕ) := hvals
            _ = n₂ := hn₂_val
      rw [htfin_card] at hcard_le
      exact hcard_le
    -- Proof comment: a concrete `k`-element positive-visit subset is bounded by its maximum.
    have hτ_le : (iteratedEntranceTime Y x k) ω ≤ N :=
      (iteratedEntranceTime_le_iff_prefixVisitCountAtLeast Y x ω k N).2 hk_le_prefix
    exact lt_of_le_of_lt hτ_le (by simp)

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Pathwise, the indicator series of finite iterated entrance times is
the counting measure of the finite-entrance index set. -/
private lemma tsum_iteratedEntranceIndicators_eq_countFiniteIteratedEntrances
    (x : E) (ω : Ω) :
    (∑' k : ℕ+,
      Set.indicator {ω' | (iteratedEntranceTime X x k) ω' < ⊤} (fun _ ↦ (1 : ℝ≥0∞)) ω) =
      @Measure.count ℕ+ ⊤ {k : ℕ+ | (iteratedEntranceTime X x k) ω < ⊤} := by
  rw [@Measure.count_apply ℕ+ ⊤ _ (by trivial)]
  -- Proof comment: evaluate the indicator series over the subtype of finite entrance indices.
  calc
    ∑' k : ℕ+, Set.indicator {ω' | (iteratedEntranceTime X x k) ω' < ⊤} (fun _ ↦ (1 : ℝ≥0∞)) ω
      = ∑' _ : {k : ℕ+ | (iteratedEntranceTime X x k) ω < ⊤}, (1 : ℝ≥0∞) := by
          symm
          simpa [Set.indicator_apply] using
            (tsum_subtype
              (s := {k : ℕ+ | (iteratedEntranceTime X x k) ω < ⊤})
              (f := fun _ : ℕ+ ↦ (1 : ℝ≥0∞)))
    _ = ENat.card {k : ℕ+ | (iteratedEntranceTime X x k) ω < ⊤} := by
          simp
    _ = ({k : ℕ+ | (iteratedEntranceTime X x k) ω < ⊤}).encard := by
          rw [ENat.card_coe_set_eq]

/-- Pathwise, the positive-time visit count equals the number of finite
iterated entrance times into `x`. -/
private lemma totalVisitsFromOne_eq_countFiniteIteratedEntrances
    (x : E) (ω : Ω) :
    totalVisitsFrom X x 1 ω = @Measure.count ℕ+ ⊤ {k : ℕ+ | (iteratedEntranceTime X x k) ω < ⊤} := by
  -- Proof comment: identify the positive visit count with the encard of the positive-visit set.
  calc
    totalVisitsFrom X x 1 ω = Measure.count {n : ℕ | 1 ≤ n ∧ X n ω = x} := by
      rw [totalVisitsFrom_eq_count]
    _ = (positiveVisitSet X x ω).encard := by
      rw [Measure.count_apply MeasurableSet.of_discrete]
      simp [positiveVisitSet]
    _ = @Measure.count ℕ+ ⊤ {k : ℕ+ | (k : ℕ∞) ≤ (positiveVisitSet X x ω).encard} := by
      symm
      exact count_pnat_le_enat_eq ((positiveVisitSet X x ω).encard)
    _ = @Measure.count ℕ+ ⊤ {k : ℕ+ | (iteratedEntranceTime X x k) ω < ⊤} := by
      congr 1
      ext k
      simpa using
        (iteratedEntranceTime_lt_top_iff_le_positiveVisitEncard X x ω k).symm

end PositiveVisitCount

open scoped ENNReal BigOperators in
/-- For a coordinatewise measurable process, the expected number of visits to `y` from time
`1` onward under `P x` is the sum of the masses of the finite entrance events into `y`,
indexed by the positive entrance number. -/
lemma greenFunctionFrom_one_eq_tsum_iteratedEntranceMasses
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (hX : IsStochasticProcess X) (x y : E) :
    greenFunctionFrom P X 1 x y =
      ∑' k : ℕ+, (P x : Measure Ω) {ω | iteratedEntranceTime X y k ω < ⊤} := by
  have hτ_meas : ∀ k : ℕ+, MeasurableSet {ω | iteratedEntranceTime X y k ω < ⊤} := by
    intro k
    rw [finiteEntranceEvent_eq_iUnion_entranceSlice X y k]
    exact MeasurableSet.iUnion fun n =>
      generatedFiltrationSpace_le_ambient X hX n _ (entranceSlice_measurable_generated X y k n)
  -- Rewrite the Green function as the expected positive visit count, replace it pathwise
  -- by the finite-entrance count, then expand as an indicator series and integrate termwise.
  calc
    greenFunctionFrom P X 1 x y = ∫⁻ ω, totalVisitsFrom X y 1 ω ∂(P x : Measure Ω) := by
      rw [greenFunctionFrom_eq_lintegral_totalVisitsFrom]
    _ = ∫⁻ ω, @Measure.count ℕ+ ⊤ {k : ℕ+ | (iteratedEntranceTime X y k) ω < ⊤} ∂(P x : Measure Ω) := by
          refine lintegral_congr_ae ?_
          filter_upwards [] with ω
          rw [totalVisitsFromOne_eq_countFiniteIteratedEntrances]
    _ = ∫⁻ ω,
          ∑' k : ℕ+,
            Set.indicator {ω' | (iteratedEntranceTime X y k) ω' < ⊤} (fun _ ↦ (1 : ℝ≥0∞)) ω
          ∂(P x : Measure Ω) := by
            refine lintegral_congr_ae ?_
            filter_upwards [] with ω
            symm
            exact tsum_iteratedEntranceIndicators_eq_countFiniteIteratedEntrances y ω
    _ = ∑' k : ℕ+,
          ∫⁻ ω,
            Set.indicator {ω' | (iteratedEntranceTime X y k) ω' < ⊤} (fun _ ↦ (1 : ℝ≥0∞)) ω
          ∂(P x : Measure Ω) := by
            rw [lintegral_tsum fun k ↦
              (measurable_const.indicator (hτ_meas k)).aemeasurable]
    _ = ∑' k : ℕ+, (P x : Measure Ω) {ω | (iteratedEntranceTime X y k) ω < ⊤} := by
          refine tsum_congr fun k ↦ ?_
          simpa using!
            (lintegral_indicator_one (μ := (P x : Measure Ω))
              (s := {ω | (iteratedEntranceTime X y k) ω < ⊤}) (hτ_meas k))

open scoped ENNReal BigOperators in
/-- The diagonal Green function from time `1` for a Markov process realization is the sum
of the real probabilities of finite iterated entrances into the starting state `x`, lifted
termwise to `ℝ≥0∞`. -/
lemma greenFunctionFromOneSelf_eq_tsum_iteratedEntranceProbabilities
    {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {Ω : Type v} [MeasurableSpace Ω] {κ : ℕ → Kernel E E}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization κ P X] (x : E) :
    greenFunctionFrom P X 1 x x =
      ∑' k : ℕ+, ENNReal.ofReal ((P x : Measure Ω).real
        {ω | iteratedEntranceTime X x k ω < ⊤}) := by
  rw [greenFunctionFrom_one_eq_tsum_iteratedEntranceMasses P X
    (IsMarkovProcessRealization.measurable_process (κ := κ) (P := P) (X := X)) x x]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Finite iterated-entrance events are measurable. -/
lemma iteratedEntranceTimeFiniteEvent_measurable
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization κ P X] (x : E) (k : ℕ+) :
    MeasurableSet {ω | (iteratedEntranceTime X x k) ω < ⊤} := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  rw [finiteEntranceEvent_eq_iUnion_entranceSlice X x k]
  exact MeasurableSet.iUnion fun n ↦
    generatedFiltrationSpace_le_ambient X hReal.measurable_process n _
      (entranceSlice_measurable_generated X x k n)

end ProbabilityTheory
