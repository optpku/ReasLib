/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Cauchy sequences and completeness

A uniform space with countably generated uniformity is complete exactly when every Cauchy
sequence converges. Uniformly continuous maps on a set preserve Cauchy sequences in that set,
and convergent sequences in pseudometric spaces are Cauchy.

Complete subspaces of separated uniform spaces are closed, and closed subspaces of complete
uniform spaces are complete. In a complete uniform space, a set is totally bounded exactly
when its closure is compact.
-/

public section

open Filter Topology
open scoped Uniformity

/-- A uniform space with countably generated uniformity is complete if and only if every
Cauchy sequence converges to a point of the space. -/
theorem UniformSpace.completeSpace_iff_cauchySeq_tendsto {X : Type*} [UniformSpace X]
    [Filter.IsCountablyGenerated (𝓤 X)] :
    CompleteSpace X ↔ ∀ u : ℕ → X, CauchySeq u → ∃ x : X, Tendsto u atTop (nhds x) := by
  constructor
  · intro hX u hu
    exact @CompleteSpace.complete X _ hX (atTop.map u) hu
  · exact UniformSpace.complete_of_cauchySeq_tendsto

/-- An incomplete uniform space with countably generated uniformity has a Cauchy
sequence that does not converge to any point of the space. -/
theorem UniformSpace.exists_cauchySeq_not_tendsto_of_not_complete {X : Type*} [UniformSpace X]
    [Filter.IsCountablyGenerated (𝓤 X)] (hX : ¬ CompleteSpace X) :
    ∃ u : ℕ → X, CauchySeq u ∧ ¬ ∃ x : X, Tendsto u atTop (nhds x) := by
  classical
  by_contra h
  apply hX
  refine UniformSpace.completeSpace_iff_cauchySeq_tendsto.mpr fun u hu ↦ ?_
  by_contra hlim
  exact h ⟨u, hu, hlim⟩

/-- A uniformly continuous function on a set maps every Cauchy sequence lying in that set
to a Cauchy sequence. -/
theorem UniformContinuousOn.comp_cauchySeq {α β ι : Type*}
    [UniformSpace α] [UniformSpace β] [Preorder ι] {s : Set α} {f : α → β}
    (hf : UniformContinuousOn f s) {u : ι → α} (hu : ∀ i, u i ∈ s)
    (hc : CauchySeq u) : CauchySeq (fun i => f (u i)) := by
  have hmem : Filter.map u Filter.atTop ≤ Filter.principal s :=
    Filter.le_principal_iff.mpr
      (show u ⁻¹' s ∈ Filter.atTop from Filter.Eventually.of_forall hu)
  simpa only [Filter.map_map, Function.comp_def] using! hc.map_of_le hf hmem

/-- A sequence converging in a pseudometric space is Cauchy. -/
theorem cauchySeq_of_tendsto {α : Type*} [PseudoMetricSpace α]
    {x : ℕ → α} {l : α} (hx : Tendsto x atTop (nhds l)) : CauchySeq x := by
  refine Metric.cauchySeq_iff.2 ?_
  intro ε hε
  have hhalf : (0 : ℝ) < ε / 2 := half_pos hε
  have hball : {y : α | dist y l < ε / 2} ∈ nhds l :=
    Metric.ball_mem_nhds _ hhalf
  have heventually : ∀ᶠ n in atTop, dist (x n) l < ε / 2 :=
    (Filter.Tendsto.eventually hx) hball
  rcases eventually_atTop.1 heventually with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hdm : dist (x m) l < ε / 2 := hN m hm
  have hdn : dist (x n) l < ε / 2 := hN n hn
  have htri : dist (x m) (x n) ≤ dist (x m) l + dist (x n) l := by
    simpa [dist_comm] using dist_triangle_left (x m) (x n) l
  have hsum : dist (x m) l + dist (x n) l < ε := by
    have h' : dist (x m) l + dist (x n) l < ε / 2 + ε / 2 := add_lt_add hdm hdn
    simpa [two_mul, add_comm, add_left_comm, add_assoc] using h'
  exact lt_of_le_of_lt htri hsum

/-- A complete subspace of a separated uniform space is closed, and a closed subspace of a
complete uniform space is complete. -/
theorem completeSpace_subtype_closed {X : Type*} [UniformSpace X] [T0Space X] {Y : Set X} :
    (CompleteSpace Y → IsClosed Y) ∧ (CompleteSpace X → IsClosed Y → CompleteSpace Y) := by
  constructor
  · intro hY
    have hcomp : IsComplete Y := (completeSpace_coe_iff_isComplete (s := Y)).1 hY
    exact IsComplete.isClosed hcomp
  · intro hX hY
    have hcomp : IsComplete Y := @IsClosed.isComplete X _ hX Y hY
    exact (completeSpace_coe_iff_isComplete (s := Y)).2 hcomp

/-- A subset of a complete uniform space is totally bounded if and only if its closure is
compact, that is, if and only if the subset is relatively compact. -/
theorem totallyBounded_iff_isCompact_closure {E : Type*} [UniformSpace E] [CompleteSpace E]
    {A : Set E} : TotallyBounded A ↔ IsCompact (closure A) := by
  rw [← totallyBounded_closure]
  exact ⟨fun hA ↦ hA.isCompact_of_isClosed isClosed_closure, IsCompact.totallyBounded⟩
