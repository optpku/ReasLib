/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointSet
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Cluster points of the endpoint sequence

A convergent sequence in a first-countable Hausdorff space has its limit as
its only possible cluster point. In a pseudometric space, if a sequence's
distance to a nonempty closed set tends to zero, every cluster point lies in
that set. Applied to the alternating endpoint sequence, the second result
puts its cluster set inside the limiting circle whenever the distances to
that circle tend to zero.
-/

public section

open Filter
open scoped Topology

namespace DFP.TwoPhaseOrbit

/-- A cluster point of a sequence equals its limit whenever the sequence converges. -/
theorem mapClusterPt_eq_of_tendsto
    {X : Type*} [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    {u : ℕ → X} {x y : X}
    (hcluster : MapClusterPt x atTop u)
    (hlim : Tendsto u atTop (𝓝 y)) :
    x = y := by
  obtain ⟨ψ, hψ, hψlim⟩ := hcluster.tendsto_subseq
  have hψtop : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hlim' : Tendsto (u ∘ ψ) atTop (𝓝 y) := hlim.comp hψtop
  exact tendsto_nhds_unique hψlim hlim'

/-- A cluster point lies in a closed nonempty set when the sequence's distance to that set
tends to zero. -/
theorem mapClusterPt_mem_of_tendsto_infDist
    {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : IsClosed s) (hsne : s.Nonempty)
    {u : ℕ → X} {x : X}
    (hcluster : MapClusterPt x atTop u)
    (hdist : Tendsto (fun n ↦ Metric.infDist (u n) s) atTop (𝓝 0)) :
    x ∈ s := by
  have hscalar :
      MapClusterPt (Metric.infDist x s) atTop
        (fun n ↦ Metric.infDist (u n) s) := by
    simpa only [Function.comp_def] using
      hcluster.continuousAt_comp (Metric.continuous_infDist_pt s).continuousAt
  have hzero : Metric.infDist x s = 0 :=
    mapClusterPt_eq_of_tendsto hscalar hdist
  exact hs.mem_iff_infDist_zero hsne |>.mpr hzero

/-- Every cluster point of a sequence belongs to a positive-scale limiting circle when the
sequence's distance to that circle tends to zero. -/
theorem mapClusterSet_subset_limitCircle_of_tendsto_infDist
    (C : EuclideanSpace ℝ (Fin 2)) (G : ℝ) (hG : 0 < G)
    {u : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hdist : ∀ x, MapClusterPt x atTop u →
      Tendsto (fun n ↦ Metric.infDist (u n) (limitCircle C G)) atTop (𝓝 0)) :
    {x : EuclideanSpace ℝ (Fin 2) | MapClusterPt x atTop u} ⊆ limitCircle C G := by
  intro x hx
  exact mapClusterPt_mem_of_tendsto_infDist
    (isClosed_limitCircle C G hG)
    (limitCircle_nonempty C G hG)
    hx (hdist x hx)

end DFP.TwoPhaseOrbit
