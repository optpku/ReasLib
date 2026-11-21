/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Basic

public section

open Filter

universe u

/-- A point lies in the closure of a sequence's range exactly when it is attained or is an
`atTop` cluster point of the sequence. -/
lemma mem_closure_range_iff_mem_or_mapClusterPt {X : Type u} [TopologicalSpace X] [T1Space X]
    {x : ℕ → X} {y : X} :
    y ∈ closure (Set.range x) ↔ y ∈ Set.range x ∨ MapClusterPt y atTop x := by
  classical
  constructor
  · intro hy
    by_cases hyrange : y ∈ Set.range x
    · exact Or.inl hyrange
    · right
      rw [mapClusterPt_iff_frequently]
      intro s hs
      rw [frequently_atTop]
      intro N
      -- Remove the closed finite prefix so that a closure witness has index at least `N`.
      have hprefix_closed : IsClosed (x '' Set.Iio N) :=
        ((Set.finite_Iio N).image x).isClosed
      have hy_prefix : y ∉ x '' Set.Iio N := by
        intro hy_prefix
        rcases hy_prefix with ⟨n, hn, hny⟩
        exact hyrange ⟨n, hny⟩
      have htail_nhds : (x '' Set.Iio N)ᶜ ∈ nhds y :=
        hprefix_closed.isOpen_compl.mem_nhds hy_prefix
      have hs_tail_nhds : s ∩ (x '' Set.Iio N)ᶜ ∈ nhds y := inter_mem hs htail_nhds
      rcases (mem_closure_iff_nhds.mp hy) _ hs_tail_nhds with ⟨z, hz_tail, hz_range⟩
      rcases hz_range with ⟨n, rfl⟩
      refine ⟨n, ?_, hz_tail.1⟩
      exact Nat.le_of_not_lt fun hn ↦ hz_tail.2 ⟨n, hn, rfl⟩
  · rintro (hyrange | hcluster)
    · exact subset_closure hyrange
    · rw [mem_closure_iff_nhds]
      intro s hs
      -- A frequently occurring neighborhood hit supplies a point of the range in the neighborhood.
      rcases ((mapClusterPt_iff_frequently.mp hcluster) s hs).exists with ⟨n, hn⟩
      exact ⟨x n, hn, ⟨n, rfl⟩⟩

namespace IsClosed

/-- A closed set containing every `atTop` cluster point of a sequence remains closed after
adjoining the sequence's range. -/
theorem union_range_of_mapClusterPt {X : Type u} [TopologicalSpace X] [SequentialSpace X]
    [T1Space X] {Γ : Set X} (hΓ : IsClosed Γ) (x : ℕ → X)
    (hcluster : ∀ y, MapClusterPt y atTop x → y ∈ Γ) : IsClosed (Γ ∪ Set.range x) := by
  -- It suffices to show that every closure point is already in the enlarged set.
  rw [← closure_subset_iff_isClosed, closure_union, hΓ.closure_eq]
  intro y hy
  rcases hy with hyΓ | hyrange
  · exact Or.inl hyΓ
  · -- The range-closure bridge separates attained values from genuine tail cluster points.
    rcases mem_closure_range_iff_mem_or_mapClusterPt.mp hyrange with hyrange | hycluster
    · exact Or.inr hyrange
    · exact Or.inl (hcluster y hycluster)

end IsClosed

open Topology

/-- A set is sequentially closed exactly when every limit of a sequence taking values in the set
belongs to the set. -/
theorem isSeqClosed_iff_tendsto_mem {X : Type u} [TopologicalSpace X] {C : Set X} :
    IsSeqClosed C ↔
      ∀ ⦃x : ℕ → X⦄ ⦃p : X⦄, (∀ n, x n ∈ C) → Tendsto x atTop (𝓝 p) → p ∈ C :=
  Iff.rfl

/-- If a sequence in a metric space visits every neighborhood strictly after every
index, then each point is the limit of a strictly increasing subsequence. -/
theorem exists_subseq_tendsto_of_tail_dense
    {X : Type u} [MetricSpace X] (x : ℕ → X)
    (h_tail : ∀ b : X, ∀ U ∈ 𝓝 b, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ x n ∈ U)
    (a : X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  -- Turn the strict tail-visit hypothesis into the cluster-point condition.
  apply MapClusterPt.tendsto_subseq
  rw [mapClusterPt_iff_frequently]
  intro U hU
  rw [frequently_atTop']
  exact h_tail a U hU

section

universe v

variable {X : Type u} [TopologicalSpace X]

private lemma eventually_mem_compl_of_isSeqClosed {s : Set X} (hs : IsSeqClosed s) {x : ℕ → X}
    {p : X} (hx : Tendsto x atTop (nhds p)) (hp : p ∈ sᶜ) :
    ∀ᶠ n in atTop, x n ∈ sᶜ := by
  by_contra hEvent
  have hFreq : ∃ᶠ n in atTop, x n ∈ s := by
    by_contra hFreq
    exact hEvent (Filter.not_frequently.mp hFreq)
  rcases extraction_of_frequently_atTop hFreq with ⟨φ, hφ_mono, hφ_mem⟩
  exact hp <| hs hφ_mem <| hx.comp hφ_mono.tendsto_atTop

private lemma seqContinuous_ulift_mem_compl_of_isSeqClosed {s : Set X} (hs : IsSeqClosed s) :
    SeqContinuous (fun x : X ↦ (ULift.up (x ∈ sᶜ) : ULift.{v} Prop)) := by
  intro x p hx
  have hmem : Tendsto (fun n ↦ x n ∈ sᶜ) atTop (nhds (p ∈ sᶜ)) :=
    tendsto_nhds_Prop.mpr (eventually_mem_compl_of_isSeqClosed hs hx)
  exact (continuous_uliftUp : Continuous (ULift.up : Prop → ULift.{v} Prop)).seqContinuous hmem

/-- A topological space is sequential if and only if every map from it to an arbitrary
topological space is continuous exactly when it is sequentially continuous. -/
theorem SequentialSpace.iff_continuous_iff_seqContinuous :
    SequentialSpace X ↔
      ∀ ⦃Y : Type v⦄ [TopologicalSpace Y] (f : X → Y), Continuous f ↔ SeqContinuous f := by
  constructor
  · intro hX Y tY f
    exact @continuous_iff_seqContinuous X Y _ tY hX f
  · intro h
    refine SequentialSpace.mk fun s hs ↦ ?_
    let f : X → ULift.{v} Prop := fun x ↦ ULift.up (x ∈ sᶜ)
    have hcont : Continuous f := (h f).2 (seqContinuous_ulift_mem_compl_of_isSeqClosed hs)
    have hcont' : Continuous (fun x : X ↦ x ∈ sᶜ) := continuous_uliftDown.comp hcont
    exact isOpen_compl_iff.mp (isOpen_iff_continuous_mem.mpr hcont')

end
