module

public import Mathlib.Topology.UniformSpace.Ascoli

public section

open Filter Topology

/-- A pointwise-convergent uniformly equicontinuous family of functions between uniform spaces
converges uniformly on every compact subset of the domain. -/
theorem tendstoUniformlyOn_of_uniformEquicontinuous
    {ι X Y : Type*} [UniformSpace X] [UniformSpace Y] {p : Filter ι}
    {F : ι → X → Y} {f : X → Y}
    (h_pointwise : ∀ x, Tendsto (fun i ↦ F i x) p (𝓝 (f x)))
    (h_eqcont : UniformEquicontinuous F) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn F f p K := by
  let 𝔖 : Set (Set X) := {K}
  have h_restrict : Tendsto ((⋃₀ 𝔖).domRestrict ∘ F) p (𝓝 ((⋃₀ 𝔖).domRestrict f)) := by
    rw [tendsto_pi_nhds]
    intro x
    exact h_pointwise (x : X)
  have h_uniform :
      Tendsto (UniformOnFun.ofFun 𝔖 ∘ F) p (𝓝 (UniformOnFun.ofFun 𝔖 f)) := by
    refine (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' ?_ ?_ p f).2 h_restrict
    · intro L hL
      rcases Set.mem_singleton_iff.mp hL with rfl
      exact hK
    · intro L _
      exact h_eqcont.equicontinuous.equicontinuousOn L
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at h_uniform
  exact h_uniform K (Set.mem_singleton K)
