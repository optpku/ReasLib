/-
Copyright (c) 2023 Wanyi He, Chenyi Li, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanyi He, Chenyi Li, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Continuous

/-!
# Interior and frontier of an epigraph

For a real-valued function on a topological space, every graph point over the
chosen domain lies on the frontier of its epigraph. Consequently every interior
point of the epigraph lies strictly above the graph. Conversely, at an interior
point of the domain where the function is continuous, every strictly greater
height gives an interior point of the epigraph.
-/

public section
open Set Filter
open scoped Topology

/-- Continuity at one interior domain point puts every strictly higher point inside the epigraph. -/
theorem mem_interior_epigraph_of_continuousAt {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {s : Set E} {x : E} {r : ℝ} (hf : ContinuousAt f x)
    (hx : x ∈ interior s) (hr : f x < r) :
    (x,r) ∈ interior {p : E×ℝ | p.1∈s ∧ f p.1≤p.2} := by
  apply mem_interior_iff_mem_nhds.mpr
  have hdom : ∀ᶠ p : E×ℝ in 𝓝 (x,r), p.1∈s :=
    continuous_fst.continuousAt.tendsto.eventually (mem_interior_iff_mem_nhds.mp hx)
  have hlt : ∀ᶠ p : E×ℝ in 𝓝 (x,r), f p.1<p.2 :=
    (hf.comp continuous_fst.continuousAt).eventually_lt continuous_snd.continuousAt hr
  exact (hdom.and hlt).mono (fun _ h ↦ ⟨h.1,h.2.le⟩)

/-- A graph point over the domain belongs to the epigraph frontier, without continuity. -/
theorem mem_frontier_epigraph {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {s : Set E} {x : E} (hx : x∈s) :
    (x,f x) ∈ frontier {p : E×ℝ | p.1∈s ∧ f p.1≤p.2} := by
  refine ⟨subset_closure ⟨hx,le_rfl⟩, ?_⟩
  intro h
  have hc : Continuous (fun r : ℝ ↦ (x,r)) := continuous_const.prodMk continuous_id
  have hp := preimage_interior_subset_interior_preimage hc h
  have he : (fun r : ℝ ↦ (x,r)) ⁻¹' {p : E×ℝ | p.1∈s ∧ f p.1≤p.2} = Ici (f x) := by
    ext r
    simp [hx]
  rw [he,interior_Ici] at hp
  exact lt_irrefl (f x) hp

/-- Every interior point of the epigraph over a comparison set lies strictly above the graph. -/
theorem interior_epigraph_subset_strict_epigraph {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {s : Set E} :
    interior {p : E × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} ⊆
      {p : E × ℝ | p.1 ∈ s ∧ f p.1 < p.2} := by
  rintro ⟨x, r⟩ hp
  have hmem : (x, r) ∈ {p : E × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} := interior_subset hp
  change x ∈ s ∧ f x ≤ r at hmem
  change x ∈ s ∧ f x < r
  obtain ⟨hx, hle⟩ := hmem
  refine ⟨hx, lt_of_le_of_ne hle ?_⟩
  intro heq
  subst r
  exact (mem_frontier_epigraph (f := f) hx).2 hp
