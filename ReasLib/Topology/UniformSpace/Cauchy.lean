module

public import Mathlib.Topology.UniformSpace.Cauchy

public section

/-- A uniformly continuous function on a set maps every Cauchy sequence lying in that set
to a Cauchy sequence. -/
theorem UniformContinuousOn.comp_cauchySeq {α β ι : Type*}
    [UniformSpace α] [UniformSpace β] [Preorder ι] {s : Set α} {f : α → β}
    (hf : UniformContinuousOn f s) {u : ι → α} (hu : ∀ i, u i ∈ s)
    (hc : CauchySeq u) : CauchySeq (fun i => f (u i)) := by
  have hmem : Filter.map u Filter.atTop ≤ Filter.principal s :=
    Filter.le_principal_iff.mpr
      (show u ⁻¹' s ∈ Filter.atTop from Filter.Eventually.of_forall hu)
  simpa only [Filter.map_map, Function.comp_def] using hc.map_of_le hf hmem
