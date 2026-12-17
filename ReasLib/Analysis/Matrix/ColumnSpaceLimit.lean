/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Limits of vectors in moving column spaces

With a left inverse at the limit, the limit of vectors in the varying column spaces
is still in the limiting column space. Use the adjugate identity to avoid any
continuity assumption on a chosen family of pseudoinverses.
-/

public section

namespace Matrix

open Filter Topology

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T2Space 𝕜]

/-- The coordinates need not converge a priori. A fixed left inverse at the limit
suffices to show the limiting vector is recovered exactly by the corresponding projection. -/
theorem mulVec_leftInverse_of_tendsto_mulVec {ι : Type*}
    {l : Filter ι} [l.NeBot] {A : Matrix n m 𝕜} {B : Matrix m n 𝕜}
    {M : ι → Matrix n m 𝕜} {u : ι → m → 𝕜} {v : n → 𝕜}
    (hBA : B * A = 1) (hM : Tendsto M l (𝓝 A))
    (hv : Tendsto (fun i => M i *ᵥ u i) l (𝓝 v)) :
    A *ᵥ (B *ᵥ v) = v := by
  let P := Matrix n m 𝕜 × (n → 𝕜)
  let f : P → n → 𝕜 := fun p =>
    p.1 *ᵥ ((B * p.1).adjugate *ᵥ (B *ᵥ p.2))
  let g : P → n → 𝕜 := fun p => (B * p.1).det • p.2
  have hf : Continuous f :=
    continuous_fst.matrix_mulVec ((continuous_const.matrix_mul continuous_fst).matrix_adjugate.matrix_mulVec
      (continuous_const.matrix_mulVec continuous_snd))
  have hg : Continuous g :=
    (continuous_const.matrix_mul continuous_fst).matrix_det.smul continuous_snd
  have he : ∀ i, f (M i,M i *ᵥ u i) = g (M i,M i *ᵥ u i) := by
    intro i
    change M i *ᵥ ((B * M i).adjugate *ᵥ (B *ᵥ (M i *ᵥ u i))) = _
    have ha : (B * M i).adjugate *ᵥ (B *ᵥ (M i *ᵥ u i)) = (B * M i).det • u i := by
      have hB : B *ᵥ (M i *ᵥ u i) = (B * M i) *ᵥ u i := mulVec_mulVec _ _ _
      rw [hB, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rw [ha, mulVec_smul]
  have ht := hM.prodMk_nhds hv
  have heq : f (A,v) = g (A,v) := by
    apply tendsto_nhds_unique (hf.continuousAt.tendsto.comp ht)
    have eq : g ∘ (fun i => (M i,M i *ᵥ u i)) =ᶠ[l] f ∘ (fun i => (M i,M i *ᵥ u i)) :=
      Eventually.of_forall fun i => (he i).symm
    exact (hg.continuousAt.tendsto.comp ht).congr' eq
  simpa [f,g,hBA] using heq

end Matrix
