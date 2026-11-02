module

public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Topology.UniformSpace.CompleteSeparated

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
  simpa only [Filter.map_map, Function.comp_def] using! hc.map_of_le hf hmem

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
