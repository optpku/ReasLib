module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

open Filter Topology

/-- A map between pseudo-metric spaces is continuous at a point exactly when every open
neighborhood of its value contains the image of an open neighborhood of that point. -/
theorem continuousAt_iff_exists_open_subset_preimage
    {X : Type*} [PseudoMetricSpace X] {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} {c : X} :
    ContinuousAt f c ↔
      ∀ ⦃U : Set Y⦄, IsOpen U → f c ∈ U →
        ∃ V : Set X, IsOpen V ∧ c ∈ V ∧ V ⊆ f ⁻¹' U := by
  constructor
  · intro hf U hU hfc
    have hpre : f ⁻¹' U ∈ 𝓝 c := hf.preimage_mem_nhds (IsOpen.mem_nhds hU hfc)
    rcases mem_nhds_iff.1 hpre with ⟨V, hVsubset, hVopen, hVc⟩
    exact ⟨V, hVopen, hVc, hVsubset⟩
  · intro hU
    refine Filter.tendsto_def.2 ?_
    intro s hs
    rcases mem_nhds_iff.1 hs with ⟨U, hUsubset, hUopen, hfcU⟩
    rcases hU hUopen hfcU with ⟨V, hVopen, hVc, hVsubset⟩
    have hVmem : V ∈ 𝓝 c := hVopen.mem_nhds hVc
    have hVs : V ⊆ f ⁻¹' s := by
      intro x hx
      exact hUsubset (hVsubset hx)
    exact mem_of_superset hVmem hVs

