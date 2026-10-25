import ReasLib
noncomputable section
open Set

-- Epigraph interior only needs point continuity, even on an arbitrary topological space.
example {E : Type*} [TopologicalSpace E] {f : E → ℝ} {s : Set E} {x : E} {r : ℝ}
    (hc : ContinuousAt f x) (hx : x∈interior s) (hr : f x<r) :
    (x,r)∈interior {p : E×ℝ | p.1∈s ∧ f p.1≤p.2} :=
  mem_interior_epigraph_of_continuousAt hc hx hr

-- The graph need not lie above an interior domain point, or be continuous.
example {E : Type*} [TopologicalSpace E] {f : E → ℝ} {s : Set E} {x : E} (hx : x∈s) :
    (x,f x)∈frontier {p : E×ℝ | p.1∈s ∧ f p.1≤p.2} := mem_frontier_epigraph hx

-- On an empty domain every continuous functional is a support, regardless of the base point.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E) :
    subdifferentialWithinAt f ∅ x = Set.univ := by
  ext g
  simp [subdifferentialWithinAt]

-- A nonempty domain can have a valid support based outside that domain.
example : (1:ℝ)∉({0}:Set ℝ) ∧
    ContinuousLinearMap.id ℝ ℝ ∈ subdifferentialWithinAt (fun _ : ℝ ↦ (0:ℝ)) {0} 1 := by
  constructor
  · norm_num
  · rw [mem_subdifferentialWithinAt]
    intro y hy
    have hy0 : y=0 := Set.mem_singleton_iff.mp hy
    subst y
    norm_num

-- The whole-space view matches the existing EReal/continuous-dual library exactly.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    {g : StrongDual ℝ E} :
    g∈subdifferentialWithinAt f univ x ↔ g∈subdifferentialAt f x := by
  rw [subdifferentialWithinAt_univ]

-- No separated norm, completeness or finite dimension is available in this context.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x : E} (hf : ConvexOn ℝ s f)
    (hc : ContinuousAt f x) (hx : x∈interior s) :
    (subdifferentialWithinAt f s x).Nonempty := hf.subdifferentialWithinAt_nonempty hc hx

-- Point continuity also yields nonemptiness for the existing full-space interface.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ConvexOn ℝ univ f) (hc : ContinuousAt f x) :
    (subdifferentialAt f x).Nonempty := by
  have h := hf.subdifferentialWithinAt_nonempty hc (by simp : x∈interior (univ : Set E))
  simpa only [subdifferentialWithinAt_univ] using h
