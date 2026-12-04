/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Subsequences and sequential continuity

A subsequential limit gives a filter cluster point, and a unique subsequential
limit implies convergence for sequences in a sequentially compact set.
For a sequence of real-valued functions bounded pointwise on a countable set,
a single subsequence converges at every point of that set.

The module also characterizes sequential spaces through continuity of maps
and gives sequence tests for continuity on subspaces, including tests using
coordinatewise convergence on subspaces of products.
-/

public section

open Filter

universe u

/-- A sequence `u` has a subsequence converging to `a` when there is a strictly increasing
extraction `φ` such that `u ∘ φ` converges to `a`. -/
@[expose] def HasSubsequenceTendstoTo {α : Type u} [TopologicalSpace α]
    (u : ℕ → α) (a : α) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds a)

/-- A sequence `u` has a subsequence converging to `a` if and only if there is a strictly
increasing index map `φ : ℕ → ℕ` for which `u ∘ φ` tends to `a` along `atTop`. -/
theorem hasSubsequenceTendstoTo_iff {α : Type u} [TopologicalSpace α]
    (u : ℕ → α) (a : α) :
    HasSubsequenceTendstoTo u a ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds a) :=
  Iff.rfl

/-- A subsequential limit `x` of a sequence `u` is a filter-based cluster point of `u`
along `atTop`. -/
theorem HasSubsequenceTendstoTo.mapClusterPt {X : Type u} [TopologicalSpace X]
    {u : ℕ → X} {x : X} (hx : HasSubsequenceTendstoTo u x) :
    MapClusterPt x atTop u := by
  rcases hx with ⟨φ, hφ, hφt⟩
  exact MapClusterPt.of_comp hφ.tendsto_atTop hφt.mapClusterPt

/-- If `x` is a subsequential limit of `u`, there is a strictly increasing index map
`φ : ℕ → ℕ` such that `u ∘ φ` converges to `x`. -/
theorem HasSubsequenceTendstoTo.exists_subseq_tendsto {X : Type u} [TopologicalSpace X]
    {u : ℕ → X} {x : X} (hx : HasSubsequenceTendstoTo u x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds x) :=
  (hasSubsequenceTendstoTo_iff u x).mp hx

/-- If a sequence of real-valued functions is pointwise bounded on a countable set, then a
single strictly increasing subsequence converges at every point of that set. -/
theorem Function.exists_subseq_pointwise_tendsto_on_countable {α : Type*}
    {s : Set α} {f : ℕ → α → ℝ} (hs : s.Countable)
    (hbounded : ∀ x ∈ s, Bornology.IsBounded (Set.range fun i : ℕ => f i x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x ∈ s, ∃ l : ℝ,
      Filter.Tendsto (fun i => f (φ i) x) Filter.atTop (nhds l) := by
  classical
  by_cases hnonempty : s.Nonempty
  · obtain ⟨x, rfl⟩ := hs.exists_eq_range hnonempty
    -- Package the evaluations into a sequence in the product space `ℕ → ℝ`.
    let u : ℕ → (ℕ → ℝ) := fun i j => f i (x j)
    -- For each coordinate choose a closed ball containing the range.
    have hR : ∀ j, ∃ r : ℝ, Set.range (fun i : ℕ => u i j) ⊆ Metric.closedBall (0 : ℝ) r := by
      intro j
      simpa [u] using (hbounded (x j) ⟨j, rfl⟩).subset_closedBall (c := (0 : ℝ))
    choose r hr using hR
    let K : Set (ℕ → ℝ) := {g | ∀ j, g j ∈ Metric.closedBall (0 : ℝ) (r j)}
    have hKcomp : IsCompact K := by
      -- Compactness of the product of compact sets.
      simpa [K] using
        (isCompact_pi_infinite (s := fun j : ℕ => Metric.closedBall (0 : ℝ) (r j))
          (fun j => by simpa using (ProperSpace.isCompact_closedBall (x := (0 : ℝ)) (r := r j))))
    have huK : ∀ i, u i ∈ K := by
      intro i j
      have : u i j ∈ Set.range (fun i : ℕ => u i j) := ⟨i, rfl⟩
      exact hr j this
    rcases hKcomp.tendsto_subseq (x := u) huK with ⟨a, _, φ, hφ, haφ⟩
    refine ⟨φ, hφ, ?_⟩
    rintro z ⟨j, rfl⟩
    refine ⟨a j, ?_⟩
    -- Evaluate the convergence in the product topology.
    have hcont : Continuous fun g : (ℕ → ℝ) => g j := continuous_apply j
    have : Filter.Tendsto (fun i => (u (φ i)) j) Filter.atTop (nhds (a j)) := by
      exact (hcont.tendsto a).comp haφ
    simpa [u] using this
  · refine ⟨id, strictMono_id, ?_⟩
    intro x hx
    exact (hnonempty ⟨x, hx⟩).elim

/-- A cluster point of a sequence in a first-countable space is the limit of a strictly
increasing subsequence on which the finite-valued labels `i` are constant. -/
theorem MapClusterPt.exists_const_subseq {X ι : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [Finite ι] {u : ℕ → X} {p : X}
    (hp : MapClusterPt p atTop u) (i : ℕ → ι) :
    ∃ ψ : ℕ → ℕ, ∃ j : ι,
      StrictMono ψ ∧ Tendsto (u ∘ ψ) atTop (nhds p) ∧ ∀ m, i (ψ m) = j := by
  obtain ⟨ψ₀, hψ₀mono, hψ₀tendsto⟩ := hp.tendsto_subseq
  obtain ⟨j, hjInf⟩ := Finite.exists_infinite_fiber (fun m : ℕ ↦ i (ψ₀ m))
  have hjOften : ∀ N, ∃ m > N, i (ψ₀ m) = j := by
    intro N
    have hjSetInf : (((fun m : ℕ ↦ i (ψ₀ m)) ⁻¹' {j}) : Set ℕ).Infinite :=
      Set.infinite_coe_iff.mp hjInf
    rcases hjSetInf.exists_gt N with ⟨m, hm_mem, hm_gt⟩
    exact ⟨m, hm_gt, hm_mem⟩
  obtain ⟨φ, hφmono, hφconst⟩ := Nat.exists_strictMono_subsequence hjOften
  -- Refining through the infinite fiber preserves convergence and fixes the label.
  exact ⟨ψ₀ ∘ φ, j, hψ₀mono.comp hφmono, hψ₀tendsto.comp hφmono.tendsto_atTop, hφconst⟩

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

namespace IsSeqCompact

/-- A sequence contained in a sequentially compact set converges to `x` if every
limit of a convergent subsequence equals `x`. -/
theorem tendsto_of_unique_subsequence_limit {X : Type u} [TopologicalSpace X]
    {C : Set X} (hC : IsSeqCompact C) {u : ℕ → X} (huC : ∀ n, u n ∈ C)
    {x : X} (hunique : ∀ y : X, HasSubsequenceTendstoTo u y → y = x) :
    Tendsto u atTop (nhds x) := by
  by_contra hu_not
  rcases Filter.not_tendsto_iff_exists_frequently_notMem.1 hu_not with ⟨U, hUx, hfreqU⟩
  rcases Filter.extraction_of_frequently_atTop hfreqU with ⟨φ, hφmono, hφU⟩
  have huφC : ∀ n, (u ∘ φ) n ∈ C := fun n ↦ huC (φ n)
  rcases hC huφC with ⟨y, _, ψ, hψmono, hconv⟩
  have hy_eq_x : y = x := by
    apply hunique y
    exact ⟨φ ∘ ψ, hφmono.comp hψmono, by simpa only [Function.comp_def] using hconv⟩
  have hconvx : Tendsto (u ∘ (φ ∘ ψ)) atTop (nhds x) := by
    simpa only [Function.comp_def, hy_eq_x] using hconv
  have hEventIn : ∀ᶠ n in atTop, u ((φ ∘ ψ) n) ∈ U := hconvx.eventually_mem hUx
  have hEventOut : ∀ᶠ n in atTop, u ((φ ∘ ψ) n) ∉ U :=
    Filter.Eventually.of_forall fun n ↦ hφU (ψ n)
  rcases (hEventIn.and hEventOut).exists with ⟨n, hnIn, hnOut⟩
  exact hnOut hnIn

/-- A sequentially compact subset of a Hausdorff space is sequentially closed. -/
theorem isSeqClosed {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X}
    (hC : IsSeqCompact C) : IsSeqClosed C := by
  intro u x hu hx
  -- Extract a convergent subsequence whose limit stays inside `C`.
  obtain ⟨y, hyC, φ, hφ_mono, hφ_tendsto⟩ := hC hu
  -- Reindex the original convergence along the subsequence map.
  have hφ_tendsto_x := hx.comp hφ_mono.tendsto_atTop
  -- In a Hausdorff space the subsequence limit must agree with the ambient limit.
  have hy_eq_x : y = x := tendsto_nhds_unique hφ_tendsto hφ_tendsto_x
  simpa [hy_eq_x] using hyC

/-- A subset `A` of a sequentially compact set `C` is sequentially compact if `A` is
sequentially closed in the ambient topological space. -/
theorem of_isSeqClosed_subset {X : Type u} [TopologicalSpace X] {A C : Set X}
    (hC : IsSeqCompact C) (hA_closed : IsSeqClosed A) (hA : A ⊆ C) : IsSeqCompact A := by
  intro u huA
  -- View the sequence as taking values in `C` and extract a convergent subsequence there.
  obtain ⟨x, hxC, φ, hφ_mono, hφ_tendsto⟩ := hC (fun n ↦ hA (huA n))
  -- The subsequence still lies in `A`, so sequential closedness forces its limit back into `A`.
  have hsubseq_mem_A : ∀ n, (u ∘ φ) n ∈ A := by
    intro n
    exact huA (φ n)
  have hxA : x ∈ A := hA_closed hsubseq_mem_A hφ_tendsto
  exact ⟨x, hxA, φ, hφ_mono, hφ_tendsto⟩

end IsSeqCompact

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

/-- A map into a subtype of a topological product converges along a filter exactly when
both coordinate maps converge to the corresponding coordinates of the limit. -/
theorem tendsto_subtype_prod_iff {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X × Y)} {p : U} {s : ι → U} {l : Filter ι} :
    Tendsto s l (𝓝 p) ↔
      Tendsto (fun i => (s i).1.1) l (𝓝 p.1.1) ∧
      Tendsto (fun i => (s i).1.2) l (𝓝 p.1.2) :=
  tendsto_subtype_rng.trans (Prod.tendsto_iff (fun i => (s i).1) p.1)

/-- A map on a Fréchet–Urysohn subtype of a product is continuous at a point exactly when it
preserves limits of sequences whose two coordinates converge to those of that point. -/
theorem continuousAt_iff_seq_tendsto_subtype_prod {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Set (X × Y)} [FrechetUrysohnSpace U] {F : U → Z} {p : U} :
    ContinuousAt F p ↔
      ∀ s : ℕ → U,
        Tendsto (fun n => (s n).1.1) atTop (𝓝 p.1.1) →
        Tendsto (fun n => (s n).1.2) atTop (𝓝 p.1.2) →
        Tendsto (fun n => F (s n)) atTop (𝓝 (F p)) := by
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  constructor
  · intro h s h₁ h₂
    exact h s (tendsto_subtype_prod_iff.mpr ⟨h₁, h₂⟩)
  · intro h s hs
    obtain ⟨h₁, h₂⟩ := tendsto_subtype_prod_iff.mp hs
    exact h s h₁ h₂

/-- A map on a sequential subtype of a product is continuous exactly when it preserves
limits of sequences converging coordinatewise to points of the subtype. -/
theorem continuous_iff_seq_tendsto_subtype_prod {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Set (X × Y)} [SequentialSpace U] {F : U → Z} :
    Continuous F ↔
      ∀ (p : U) (s : ℕ → U),
        Tendsto (fun n => (s n).1.1) atTop (𝓝 p.1.1) →
        Tendsto (fun n => (s n).1.2) atTop (𝓝 p.1.2) →
        Tendsto (fun n => F (s n)) atTop (𝓝 (F p)) := by
  rw [continuous_iff_seqContinuous]
  constructor
  · intro h p s h₁ h₂
    exact h (tendsto_subtype_prod_iff.mpr ⟨h₁, h₂⟩)
  · intro h s p hs
    obtain ⟨h₁, h₂⟩ := tendsto_subtype_prod_iff.mp hs
    exact h p s h₁ h₂

/-- A function is continuous on a sequential subspace precisely when it preserves the
limits of ambient sequences lying entirely in that subspace, at every point of the subspace. -/
theorem Function.continuousRelativeTo_iff_seq_tendsto {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (S : Set X)
    [SequentialSpace S] :
    ContinuousOn f S ↔
      ∀ x ∈ S, ∀ y : ℕ → X, (∀ k, y k ∈ S) →
        Tendsto y atTop (nhds x) → Tendsto (fun k => f (y k)) atTop (nhds (f x)) := by
  constructor
  · intro h x hx y hyS hy
    exact (h x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy (Eventually.of_forall hyS))
  · rw [continuousOn_iff_continuous_restrict, continuous_iff_seqContinuous]
    intro h y x hy
    exact h x x.property (fun k => y k) (fun k => (y k).property)
      (continuous_subtype_val.continuousAt.tendsto.comp hy)
