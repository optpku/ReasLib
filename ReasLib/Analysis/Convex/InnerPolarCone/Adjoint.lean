/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.InnerPolarCone.Bipolar
import ReasLib.Analysis.Convex.ConeProjection

/-!
# Negative polar cones and adjoints

For a continuous linear map between real Hilbert spaces, the negative polar
of the preimage of a nonempty closed convex cone is the closure of the adjoint
image of the cone's negative polar. Equivalently, the preimage of such a cone
under the adjoint is the negative polar of the original map's image of the
cone's negative polar.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 6.
-/

public section

namespace Set

open scoped InnerProductSpace Pointwise

universe u v

variable {𝓗 : Type u} {𝓚 : Type v}
variable [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
variable [NormedAddCommGroup 𝓚] [InnerProductSpace ℝ 𝓚] [CompleteSpace 𝓚]

/-- The adjoint maps the negative polar of a proper cone into the negative polar of the
preimage of that cone under the original map. -/
private theorem adjoint_image_polarCone_subset_polarCone_preimage
    (L : 𝓗 →L[ℝ] 𝓚) (K : ProperCone ℝ 𝓚) :
    L.adjoint '' ((K : Set 𝓚)ᵒ⊖) ⊆ (L ⁻¹' (K : Set 𝓚))ᵒ⊖ := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_polarCone_iff_forall_inner_nonpos]
  intro x hx
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (mem_polarCone_iff_forall_inner_nonpos.mp hv) (L x) hx

/-- Every vector in the negative polar of the preimage of a proper cone belongs to the
closure of the adjoint image of the cone's negative polar. -/
private theorem mem_closure_adjoint_image_polarCone_of_mem_polarCone_preimage
    (L : 𝓗 →L[ℝ] 𝓚) (K : ProperCone ℝ 𝓚) {u : 𝓗}
    (hu : u ∈ (L ⁻¹' (K : Set 𝓚))ᵒ⊖) :
    u ∈ closure (L.adjoint '' ((K : Set 𝓚)ᵒ⊖)) := by
  let D : ProperCone ℝ 𝓗 := (ProperCone.innerDual (-(K : Set 𝓚))).map L.adjoint
  let p : 𝓗 := projectionPoint (D : Set 𝓗) D.isChebyshev u
  have hD_carrier : (D : Set 𝓗) = closure (L.adjoint '' ((K : Set 𝓚)ᵒ⊖)) := by
    calc
      (D : Set 𝓗) = closure (L.adjoint '' (ProperCone.innerDual (-(K : Set 𝓚)) : Set 𝓚)) :=
        Set.ext fun x => ProperCone.mem_map
          (f := L.adjoint) (C := ProperCone.innerDual (-(K : Set 𝓚))) (y := x)
      _ = closure (L.adjoint '' ((K : Set 𝓚)ᵒ⊖)) := by
        rw [polarCone_eq_innerDual_neg (K : Set 𝓚)]
  have hresidual_Dpolar : u - p ∈ (D : Set 𝓗)ᵒ⊖ :=
    D.sub_mem_polarCone_of_eq_projectionPoint (x := u) (p := p) rfl
  have hresidual_imagepolar : u - p ∈ (L.adjoint '' ((K : Set 𝓚)ᵒ⊖))ᵒ⊖ := by
    rwa [hD_carrier, polarCone_closure_eq] at hresidual_Dpolar
  have hLu_in_K : L (u - p) ∈ (K : Set 𝓚) := by
    rw [← ProperCone.polarCone_polarCone_eq K, mem_polarCone_iff_forall_inner_nonpos]
    intro v hv
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (mem_polarCone_iff_forall_inner_nonpos.mp hresidual_imagepolar)
      (L.adjoint v) (mem_image_of_mem _ hv)
  have hinner : ⟪u, u - p⟫_ℝ ≤ 0 := by
    rw [← real_inner_comm u (u - p)]
    exact (mem_polarCone_iff_forall_inner_nonpos.mp hu) (u - p) hLu_in_K
  have hu_mem_D : u ∈ (D : Set 𝓗) :=
    D.mem_of_inner_sub_projectionPoint_nonpos u hinner
  rwa [hD_carrier] at hu_mem_D

/-- The negative polar cone of the preimage of a nonempty closed convex cone under a continuous
linear map between real Hilbert spaces is the closure of the adjoint image of the cone's negative
polar. -/
theorem polarCone_preimage_eq_closure_adjoint_image_polarCone
    (L : 𝓗 →L[ℝ] 𝓚) (K : ProperCone ℝ 𝓚) :
    (L ⁻¹' (K : Set 𝓚))ᵒ⊖ = closure (L.adjoint '' ((K : Set 𝓚)ᵒ⊖)) := by
  apply Subset.antisymm
  · intro u hu
    exact mem_closure_adjoint_image_polarCone_of_mem_polarCone_preimage L K hu
  · exact closure_minimal (adjoint_image_polarCone_subset_polarCone_preimage L K)
      (isClosed_polarCone (L ⁻¹' (K : Set 𝓚)))

/-- For a continuous linear map between real Hilbert spaces, the preimage of a nonempty closed
convex cone under the adjoint is the negative polar of the original map's image of the cone's
negative polar. -/
theorem preimage_adjoint_eq_polarCone_image_polarCone
    (L : 𝓗 →L[ℝ] 𝓚) (U : ProperCone ℝ 𝓗) :
    L.adjoint ⁻¹' (U : Set 𝓗) = (L '' ((U : Set 𝓗)ᵒ⊖))ᵒ⊖ := by
  let E : ProperCone ℝ 𝓚 := U.comap L.adjoint
  have hE_carrier : (E : Set 𝓚) = L.adjoint ⁻¹' (U : Set 𝓗) :=
    ProperCone.coe_comap L.adjoint U
  calc
    L.adjoint ⁻¹' (U : Set 𝓗) = (E : Set 𝓚) := hE_carrier.symm
    _ = (E : Set 𝓚)ᵒ⊖ᵒ⊖ := (ProperCone.polarCone_polarCone_eq E).symm
    _ = (L.adjoint ⁻¹' (U : Set 𝓗))ᵒ⊖ᵒ⊖ := by rw [hE_carrier]
    _ = (closure (L.adjoint.adjoint '' ((U : Set 𝓗)ᵒ⊖)))ᵒ⊖ := by
      rw [polarCone_preimage_eq_closure_adjoint_image_polarCone L.adjoint U]
    _ = (closure (L '' ((U : Set 𝓗)ᵒ⊖)))ᵒ⊖ := by rw [ContinuousLinearMap.adjoint_adjoint]
    _ = (L '' ((U : Set 𝓗)ᵒ⊖))ᵒ⊖ := polarCone_closure_eq _

end Set
