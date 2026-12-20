/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import ReasLib.Analysis.MetricSpace.Sequence

/-!
# ω-limit sets of sequences

In a first-countable space, the ω-limit set of an orbit from a single
starting point consists of its subsequential limits. These limits can also
be reached along successor indices tending to infinity.

If a sequence stays in a compact subset of a Hausdorff space, it eventually
lies in every open neighborhood of its ω-limit set. In a metric space,
compactness of the closure of the range makes the ω-limit set compact and
the distance to it tend to zero. If successive terms also get arbitrarily
close, the ω-limit set is nonempty and connected.
-/

public section

open scoped Topology
open Filter Set

universe u

/-- In a first-countable space, a point belongs to the ω-limit of a singleton
exactly when the corresponding orbit converges to it along strictly increasing indices. -/
theorem mem_omegaLimit_singleton_iff_subseq_tendsto {α β : Type*}
    [TopologicalSpace β] [FirstCountableTopology β] (ϕ : ℕ → α → β) (x : α) (y : β) :
    y ∈ omegaLimit Filter.atTop ϕ {x} ↔
      ∃ s : ℕ → ℕ, StrictMono s ∧
        Filter.Tendsto ((fun k ↦ ϕ k x) ∘ s) Filter.atTop (nhds y) := by
  -- Singleton ω-limit membership is the cluster-point condition for the orbit.
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  constructor
  · -- First countability yields a convergent subsequence at each cluster point.
    intro cluster
    exact cluster.tendsto_subseq
  · -- The increasing indices tend to infinity, so the subsequence limit is a cluster point.
    rintro ⟨s, increasing, converges⟩
    exact MapClusterPt.of_comp increasing.tendsto_atTop converges.mapClusterPt

/-- For a sequence with compact range closure, the distance from its terms to its
ω-limit set of subsequential limits tends to zero. -/
theorem Metric.tendsto_infDist_omegaLimit {E : Type u} [MetricSpace E]
    (z : ℕ → E) (hCompact : IsCompact (closure (Set.range z))) :
    let Ω := omegaLimit Filter.atTop (fun k (_ : Unit) ↦ z k) {()}
    Filter.Tendsto (fun k ↦ Metric.infDist (z k) Ω) Filter.atTop (𝓝 0) := by
  intro Ω
  -- The open ε-sublevel sets of the distance function contain every limit point.
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hOpen := (isOpen_Iio (a := ε)).preimage (Metric.continuous_infDist_pt Ω)
  have hSub : Ω ⊆ (fun x ↦ Metric.infDist x Ω) ⁻¹' Iio ε := by
    intro x hx
    exact (Metric.infDist_zero_of_mem hx).trans_lt hε
  have hAbsorb : ∀ᶠ k in atTop, MapsTo (fun _ : Unit ↦ z k) {()} (closure (Set.range z)) :=
    Eventually.of_forall fun k _ _ ↦ subset_closure (mem_range_self k)
  have hMaps := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop (fun k (_ : Unit) ↦ z k) {()} hCompact hAbsorb hOpen hSub
  refine hMaps.mono fun k hk ↦ ?_
  have hLt : Metric.infDist (z k) Ω < ε := hk (mem_singleton ())
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hLt

/-- The ω-limit set of subsequential limits of a sequence with compact range
closure is compact. -/
theorem Metric.isCompact_omegaLimit {E : Type u} [MetricSpace E]
    (z : ℕ → E) (hCompact : IsCompact (closure (Set.range z))) :
    IsCompact (omegaLimit Filter.atTop (fun k (_ : Unit) ↦ z k) {()}) := by
  -- The ω-limit is a closed subset of the compact closure of the full image.
  refine hCompact.of_isClosed_subset (isClosed_omegaLimit _ _ _) ?_
  simpa only [image2_singleton_right, image_univ] using
    (omegaLimit_subset_closure_image2 atTop (fun k (_ : Unit) ↦ z k) {()} univ_mem)

/-- If a sequence has compact range closure and the distances between successive
terms tend to zero, its ω-limit set of subsequential limits is nonempty and connected. -/
theorem Metric.isConnected_omegaLimit {E : Type u} [MetricSpace E]
    (z : ℕ → E) (hCompact : IsCompact (closure (Set.range z)))
    (hStep : Filter.Tendsto (fun k ↦ dist (z (k + 1)) (z k)) Filter.atTop (𝓝 0)) :
    IsConnected (omegaLimit Filter.atTop (fun k (_ : Unit) ↦ z k) {()}) := by
  have hDist : (fun k ↦ dist (z k) (z (k + 1))) = (fun k ↦ dist (z (k + 1)) (z k)) :=
    funext fun k ↦ dist_comm (z k) (z (k + 1))
  have hConnected := hCompact.isConnected_setOf_mapClusterPt_of_tendsto_dist_succ
    (u := z) (fun k ↦ subset_closure (mem_range_self k)) (by rwa [hDist])
  have hOmega : omegaLimit atTop (fun k (_ : Unit) ↦ z k) {()} = {x | MapClusterPt x atTop z} := by
    ext x
    exact mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun k (_ : Unit) ↦ z k) () x
  rw [hOmega]
  exact hConnected

/-- A sequence contained in a compact set eventually lies in every
open neighborhood of its ω-limit. -/
theorem eventually_mem_of_omegaLimit_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {w : ℕ → X} {K U : Set X} (hK : IsCompact K) (hw : ∀ k, w k ∈ K) (hU : IsOpen U)
    (hΩ : omegaLimit atTop (fun k (_ : Unit) ↦ w k) {()} ⊆ U) :
    ∀ᶠ k in atTop, w k ∈ U := by
  -- Specialize compact absorption to the singleton input.
  have hAbsorb : ∀ᶠ k in atTop, MapsTo (fun _ : Unit ↦ w k) {()} K :=
    Eventually.of_forall fun k _ _ ↦ hw k
  exact (eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop _ _ hK hAbsorb hU hΩ).mono fun _ hk ↦ hk (mem_singleton ())

/-- Every ω-limit point is the limit of a cofinal subsequence of
successor iterates. -/
theorem exists_tendsto_succ_of_mem_omegaLimit {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {w : ℕ → X} {x : X} (hx : x ∈ omegaLimit atTop (fun k (_ : Unit) ↦ w k) {()}) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto (fun j ↦ w (a j + 1)) atTop (𝓝 x) := by
  -- Shifting the mapped atTop filter by one leaves its cluster points unchanged.
  have hCluster := (mem_omegaLimit_singleton_iff_mapClusterPt atTop _ () x).mp hx
  have hShift : MapClusterPt x atTop (w ∘ fun k ↦ k + 1) := by
    rw [mapClusterPt_comp, map_add_atTop_eq_nat]
    exact hCluster
  obtain ⟨a, ha, hlim⟩ := hShift.tendsto_subseq
  exact ⟨a, ha.tendsto_atTop, hlim⟩
