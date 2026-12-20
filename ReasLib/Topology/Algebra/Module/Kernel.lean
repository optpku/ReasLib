/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-! # Kernels of pointwise limits of linear maps -/

public section

open Filter Topology

namespace LinearMap

variable {𝕜 E F G α : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [T2Space F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [T2Space G]
  {l : Filter α} [l.NeBot] {K : Submodule 𝕜 E}
  {A : α → E →ₗ[𝕜] F} {a : E →ₗ[𝕜] F}

/-- A pointwise limit annihilates any fixed subspace eventually contained
in the kernels. No topology on the source is needed. -/
theorem le_ker_of_tendsto (hA : ∀ v, Tendsto (fun i => A i v) l (𝓝 (a v)))
    (hk : ∀ᶠ i in l, K ≤ ker (A i)) : K ≤ ker a := by
  intro v hv
  exact tendsto_nhds_unique (hA v) (tendsto_const_nhds.congr'
    (hk.mono fun i hi => (show A i v = 0 from hi hv).symm))

/-- At a limit with unchanged nullity, kernel inclusion passes to the
limit for a pair of pointwise convergent families with stable first kernel. -/
theorem ker_eq_and_le_of_tendsto [FiniteDimensional 𝕜 E]
    {B : α → E →ₗ[𝕜] G} {b : E →ₗ[𝕜] G}
    (hA : ∀ v, Tendsto (fun i => A i v) l (𝓝 (a v)))
    (hB : ∀ v, Tendsto (fun i => B i v) l (𝓝 (b v)))
    (hK : ∀ᶠ i in l, ker (A i) = K)
    (hd : Module.finrank 𝕜 K = Module.finrank 𝕜 (ker a))
    (hz : ∀ᶠ i in l, ker (A i) ≤ ker (B i)) :
    K = ker a ∧ ker a ≤ ker b := by
  have hk := hK.mono (fun i hi => hi.ge)
  have he := Submodule.eq_of_le_of_finrank_eq (le_ker_of_tendsto hA hk) hd
  exact ⟨he, he.ge.trans (le_ker_of_tendsto hB (hk.and hz |>.mono
    fun _ h => h.1.trans h.2))⟩

end LinearMap

end
