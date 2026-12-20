/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Bases
public import Mathlib.Order.LiminfLimsup

/-!
# Tail extrema of real sequences

The limit superior is the infimum of the tail suprema, and the limit inferior
is the supremum of the tail infima. For bounded real sequences, the two tail
sequences converge monotonically to these values. The extended-real versions
give the corresponding limits without a boundedness assumption. Both versions
are related to Mathlib's filter limit superior and limit inferior.

For a bounded sequence, each extremal limit is attained as a subsequential
limit, and the bounds also control the limit inferior and superior of each
subsequence. The sequence converges exactly when its two extremal limits agree.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 2.3.
-/

@[expose] public section

/-- The upper tail supremum sequence `a_n = sup { x_k | k ≥ n }` attached to a
real sequence `x`. -/
noncomputable def tailSupSequence (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ k ≥ n, y = x k}

/-- The lower tail infimum sequence `b_n = inf { x_k | k ≥ n }` attached to a
real sequence `x`. -/
noncomputable def tailInfSequence (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf {y : ℝ | ∃ k ≥ n, y = x k}

/-- The limit superior of a real sequence, realized as the infimum of the tail
suprema. -/
noncomputable def limsupSequence (x : ℕ → ℝ) : ℝ :=
  sInf (Set.range (tailSupSequence x))

/-- The limit inferior of a real sequence, realized as the supremum of the tail
infima. -/
noncomputable def liminfSequence (x : ℕ → ℝ) : ℝ :=
  sSup (Set.range (tailInfSequence x))

/-- The supremum in the extended reals of the terms at or after an index. -/
noncomputable def tailSupSequenceEReal (x : ℕ → ℝ) (n : ℕ) : EReal :=
  sSup {y : EReal | ∃ k ≥ n, y = (x k : EReal)}

/-- The infimum in the extended reals of the terms at or after an index. -/
noncomputable def tailInfSequenceEReal (x : ℕ → ℝ) (n : ℕ) : EReal :=
  sInf {y : EReal | ∃ k ≥ n, y = (x k : EReal)}

/-- The limit superior of a (possibly unbounded) real sequence, valued in `ℝ∞`. -/
noncomputable def limsupSequenceEReal (x : ℕ → ℝ) : EReal :=
  sInf (Set.range (tailSupSequenceEReal x))

/-- The limit inferior of a (possibly unbounded) real sequence, valued in `ℝ∞`. -/
noncomputable def liminfSequenceEReal (x : ℕ → ℝ) : EReal :=
  sSup (Set.range (tailInfSequenceEReal x))

/-- The extended-real limsup defined via tail suprema coincides with the
`Filter.limsup` of the sequence viewed in `ℝ∞`. -/
lemma limsupSequenceEReal_eq_filter_limsup (x : ℕ → ℝ) :
    limsupSequenceEReal x =
      Filter.limsup (fun n => (x n : EReal)) Filter.atTop := by
  classical
  -- rewrite the tail supremum in terms of a two-parameter `iSup`
  have htail :
      ∀ n, tailSupSequenceEReal x n = ⨆ k ≥ n, (x k : EReal) := by
    intro n
    apply le_antisymm
    · -- any element of the tail is bounded above by the `iSup`
      refine sSup_le ?_
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)
    · -- the `iSup` is bounded above by the tail supremum
      refine iSup₂_le ?_
      intro k hk
      have hmem :
          (x k : EReal) ∈ {y : EReal | ∃ t ≥ n, y = (x t : EReal)} :=
        ⟨k, hk, rfl⟩
      exact le_sSup hmem
  -- identify the `sInf` of the range with an `iInf`
  have hInf :
      limsupSequenceEReal x = ⨅ n, tailSupSequenceEReal x n := by
    simp [limsupSequenceEReal, sInf_range]
  calc
    limsupSequenceEReal x
        = ⨅ n, tailSupSequenceEReal x n := hInf
    _ = ⨅ n, ⨆ k ≥ n, (x k : EReal) := by
      refine iInf_congr ?_
      intro n
      exact htail n
    _ = Filter.limsup (fun n => (x n : EReal)) Filter.atTop := by
      symm
      exact Filter.limsup_eq_iInf_iSup_of_nat (u := fun n => (x n : EReal))

/-- The extended-real liminf defined via tail infima coincides with the
`Filter.liminf` of the sequence viewed in `ℝ∞`. -/
lemma liminfSequenceEReal_eq_filter_liminf (x : ℕ → ℝ) :
    liminfSequenceEReal x =
      Filter.liminf (fun n => (x n : EReal)) Filter.atTop := by
  classical
  -- rewrite the tail infimum using a two-parameter `iInf`
  have htail :
      ∀ n, tailInfSequenceEReal x n = ⨅ k ≥ n, (x k : EReal) := by
    intro n
    apply le_antisymm
    · -- the tail infimum is a lower bound for every tail term
      refine le_iInf ?_
      intro k
      refine le_iInf ?_
      intro hk
      have hmem :
          (x k : EReal) ∈ {y : EReal | ∃ t ≥ n, y = (x t : EReal)} :=
        ⟨k, hk, rfl⟩
      exact sInf_le hmem
    · -- the `iInf` is a lower bound for the tail, hence below its infimum
      have hnonempty :
          ({y : EReal | ∃ k ≥ n, y = (x k : EReal)}).Nonempty :=
        ⟨(x n : EReal), ⟨n, le_rfl, rfl⟩⟩
      refine le_csInf hnonempty ?_
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      -- `⨅ k ≥ n, x k` is bounded above by its `k`-th summand
      exact
        le_trans
          (iInf_le (fun k => ⨅ _ : k ≥ n, (x k : EReal)) k)
          (iInf_le (fun _ : k ≥ n => (x k : EReal)) hk)
  -- identify the `sSup` of the range with an `iSup`
  have hSup :
      liminfSequenceEReal x = ⨆ n, tailInfSequenceEReal x n := by
    simp [liminfSequenceEReal, sSup_range]
  calc
    liminfSequenceEReal x
        = ⨆ n, tailInfSequenceEReal x n := hSup
    _ = ⨆ n, ⨅ k ≥ n, (x k : EReal) := by
      refine iSup_congr ?_
      intro n
      exact htail n
    _ = Filter.liminf (fun n => (x n : EReal)) Filter.atTop := by
      symm
      exact Filter.liminf_eq_iSup_iInf_of_nat (u := fun n => (x n : EReal))

namespace Real

/-- Every term in a tail lies below its supremum if the sequence is bounded above. -/
lemma le_tailSupSequence {x : ℕ → ℝ} (hx : BddAbove (Set.range x))
    {n k : ℕ} (hk : n ≤ k) : x k ≤ tailSupSequence x n := by
  exact le_csSup (hx.mono (by rintro y ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)) ⟨k, hk, rfl⟩

/-- Every term in a tail lies above its infimum if the sequence is bounded below. -/
lemma tailInfSequence_le {x : ℕ → ℝ} (hx : BddBelow (Set.range x))
    {n k : ℕ} (hk : n ≤ k) : tailInfSequence x n ≤ x k := by
  exact csInf_le (hx.mono (by rintro y ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)) ⟨k, hk, rfl⟩

/-- The tail suprema of a sequence bounded above decrease with the index. -/
lemma tailSupSequence_antitone {x : ℕ → ℝ} (hx : BddAbove (Set.range x)) :
    Antitone (tailSupSequence x) := by
  intro m n hmn
  exact csSup_le_csSup
    (hx.mono (by rintro y ⟨j, _, rfl⟩; exact ⟨j, rfl⟩))
    ⟨x n, n, le_rfl, rfl⟩ (by rintro y ⟨k, hk, rfl⟩; exact ⟨k, hmn.trans hk, rfl⟩)

/-- The tail infima of a sequence bounded below increase with the index. -/
lemma tailInfSequence_monotone {x : ℕ → ℝ} (hx : BddBelow (Set.range x)) :
    Monotone (tailInfSequence x) := by
  intro m n hmn
  exact csInf_le_csInf
    (hx.mono (by rintro y ⟨j, _, rfl⟩; exact ⟨j, rfl⟩))
    ⟨x n, n, le_rfl, rfl⟩ (by rintro y ⟨k, hk, rfl⟩; exact ⟨k, hmn.trans hk, rfl⟩)

private lemma bddBelow_tailSup {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    BddBelow (Set.range (tailSupSequence x)) := by
  obtain ⟨a, ha⟩ := hx.bddBelow
  exact ⟨a, by rintro y ⟨n, rfl⟩; exact (ha ⟨n, rfl⟩).trans (le_tailSupSequence hx.bddAbove le_rfl)⟩

private lemma bddAbove_tailInf {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    BddAbove (Set.range (tailInfSequence x)) := by
  obtain ⟨a, ha⟩ := hx.bddAbove
  exact ⟨a, by rintro y ⟨n, rfl⟩; exact (tailInfSequence_le hx.bddBelow le_rfl).trans (ha ⟨n, rfl⟩)⟩

/-- For a bounded real sequence, the upper tail extrema tend to their infimum. -/
lemma tendsto_tailSupSequence {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    Filter.Tendsto (tailSupSequence x) Filter.atTop (nhds (limsupSequence x)) := by
  exact tendsto_atTop_isGLB (tailSupSequence_antitone hx.bddAbove)
    (Real.isGLB_sInf (Set.range_nonempty _) (bddBelow_tailSup hx))

/-- For a bounded real sequence, the lower tail extrema tend to their supremum. -/
lemma tendsto_tailInfSequence {x : ℕ → ℝ} (hx : Bornology.IsBounded (Set.range x)) :
    Filter.Tendsto (tailInfSequence x) Filter.atTop (nhds (liminfSequence x)) := by
  exact tendsto_atTop_isLUB (tailInfSequence_monotone hx.bddBelow)
    (Real.isLUB_sSup (Set.range_nonempty _) (bddAbove_tailInf hx))

/-- For bounded real sequences, the infimum of tail suprema is the filter limit superior. -/
lemma limsupSequence_eq_filter_limsup {x : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) :
    limsupSequence x = Filter.limsup x Filter.atTop := by
  apply le_antisymm
  · apply Filter.le_limsup_of_le hx.bddAbove.isBoundedUnder_of_range
    intro b hb
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hb
    exact (csInf_le (bddBelow_tailSup hx) (Set.mem_range_self n)).trans
      (csSup_le ⟨x n, n, le_rfl, rfl⟩ (by rintro y ⟨k, hk, rfl⟩; exact hn k hk))
  · apply le_csInf (Set.range_nonempty _)
    rintro y ⟨n, rfl⟩
    exact Filter.limsup_le_of_le hx.bddBelow.isBoundedUnder_of_range.isCoboundedUnder_le
      (Filter.eventually_atTop.2 ⟨n, fun k hk => le_tailSupSequence hx.bddAbove hk⟩)

/-- For bounded real sequences, the supremum of tail infima is the filter limit inferior. -/
lemma liminfSequence_eq_filter_liminf {x : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) :
    liminfSequence x = Filter.liminf x Filter.atTop := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro y ⟨n, rfl⟩
    exact Filter.le_liminf_of_le hx.bddAbove.isBoundedUnder_of_range.isCoboundedUnder_ge
      (Filter.eventually_atTop.2 ⟨n, fun k hk => tailInfSequence_le hx.bddBelow hk⟩)
  · apply Filter.liminf_le_of_le hx.bddBelow.isBoundedUnder_of_range
    intro b hb
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hb
    exact (le_csInf (s := {y : ℝ | ∃ k ≥ n, y = x k}) ⟨x n, n, le_rfl, rfl⟩ (by rintro y ⟨k, hk, rfl⟩; exact hn k hk)).trans
      (le_csSup (bddAbove_tailInf hx) (Set.mem_range_self n))

/-- A bounded real sequence has subsequences tending to its limit superior and limit inferior. -/
theorem exists_subsequences_tendsto_limsup_liminf {x : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (x ∘ φ) Filter.atTop (nhds (limsupSequence x))) ∧
      (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Filter.Tendsto (x ∘ ψ) Filter.atTop (nhds (liminfSequence x))) := by
  have hu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop x := hx.bddAbove.isBoundedUnder_of_range
  have hl : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop x := hx.bddBelow.isBoundedUnder_of_range
  obtain ⟨φ, hφ, hsup⟩ := (MapClusterPt.limsup hl.isCoboundedUnder_le hu).tendsto_subseq
  obtain ⟨ψ, hψ, hinf⟩ := (MapClusterPt.liminf hu.isCoboundedUnder_ge hl).tendsto_subseq
  constructor
  · exact ⟨φ, hφ, by simpa only [limsupSequence_eq_filter_limsup hx] using hsup⟩
  · exact ⟨ψ, hψ, by simpa only [liminfSequence_eq_filter_liminf hx] using hinf⟩

/-- A bounded real sequence has a limit if and only if its limit inferior and limit superior agree. -/
theorem exists_tendsto_iff_liminf_eq_limsup {x : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) :
    (∃ L : ℝ, Filter.Tendsto x Filter.atTop (nhds L)) ↔
      liminfSequence x = limsupSequence x := by
  rw [liminfSequence_eq_filter_liminf hx, limsupSequence_eq_filter_limsup hx]
  constructor
  · rintro ⟨L, hL⟩
    exact hL.liminf_eq.trans hL.limsup_eq.symm
  · intro heq
    exact ⟨Filter.limsup x Filter.atTop,
      tendsto_of_liminf_eq_limsup heq rfl hx.bddAbove.isBoundedUnder_of_range
        hx.bddBelow.isBoundedUnder_of_range⟩

/-- The limit inferior and limit superior of a bounded convergent real sequence equal its limit. -/
theorem liminf_eq_and_limsup_eq_of_tendsto {x : ℕ → ℝ} {L : ℝ}
    (hx : Bornology.IsBounded (Set.range x))
    (hconv : Filter.Tendsto x Filter.atTop (nhds L)) :
    liminfSequence x = L ∧ limsupSequence x = L := by
  rw [liminfSequence_eq_filter_liminf hx, limsupSequence_eq_filter_limsup hx]
  exact ⟨hconv.liminf_eq, hconv.limsup_eq⟩

/-- The limit inferior and limit superior of a subsequence of a bounded real sequence
lie between the original sequence's limit inferior and limit superior. -/
theorem liminf_limsup_subsequence_bounds {x : ℕ → ℝ}
    (hx : Bornology.IsBounded (Set.range x)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    liminfSequence x ≤ liminfSequence (x ∘ φ) ∧
      liminfSequence (x ∘ φ) ≤ limsupSequence (x ∘ φ) ∧
        limsupSequence (x ∘ φ) ≤ limsupSequence x := by
  have hsB : Bornology.IsBounded (Set.range (x ∘ φ)) :=
    hx.subset (by rintro y ⟨n, rfl⟩; exact ⟨φ n, rfl⟩)
  rw [liminfSequence_eq_filter_liminf hx, limsupSequence_eq_filter_limsup hx,
    liminfSequence_eq_filter_liminf hsB, limsupSequence_eq_filter_limsup hsB]
  have hu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop x := hx.bddAbove.isBoundedUnder_of_range
  have hl : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop x := hx.bddBelow.isBoundedUnder_of_range
  have ht := hφ.tendsto_atTop
  exact ⟨ht.liminf_le_liminf_comp (hu.mono ht).isCoboundedUnder_ge hl,
    Filter.liminf_le_limsup hsB.bddAbove.isBoundedUnder_of_range hsB.bddBelow.isBoundedUnder_of_range,
    ht.limsup_comp_le_limsup (hl.mono ht).isCoboundedUnder_le hu⟩

/-- Extended-real tail suprema decrease with the index. -/
lemma tailSupSequenceEReal_antitone (x : ℕ → ℝ) : Antitone (tailSupSequenceEReal x) := by
  intro m n hmn
  exact sSup_le_sSup (by rintro y ⟨k, hk, rfl⟩; exact ⟨k, hmn.trans hk, rfl⟩)

/-- Extended-real tail infima increase with the index. -/
lemma tailInfSequenceEReal_monotone (x : ℕ → ℝ) : Monotone (tailInfSequenceEReal x) := by
  intro m n hmn
  exact sInf_le_sInf (by rintro y ⟨k, hk, rfl⟩; exact ⟨k, hmn.trans hk, rfl⟩)

/-- Extended-real tail suprema converge to their infimum. -/
lemma tendsto_tailSupSequenceEReal (x : ℕ → ℝ) :
    Filter.Tendsto (tailSupSequenceEReal x) Filter.atTop (nhds (limsupSequenceEReal x)) := by
  simpa [limsupSequenceEReal] using! tendsto_atTop_iInf (tailSupSequenceEReal_antitone x)

/-- Extended-real tail infima converge to their supremum. -/
lemma tendsto_tailInfSequenceEReal (x : ℕ → ℝ) :
    Filter.Tendsto (tailInfSequenceEReal x) Filter.atTop (nhds (liminfSequenceEReal x)) := by
  simpa [liminfSequenceEReal] using! tendsto_atTop_iSup (tailInfSequenceEReal_monotone x)

end Real
