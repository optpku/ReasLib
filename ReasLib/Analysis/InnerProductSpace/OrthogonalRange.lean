/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Restriction to the orthogonal complement of the kernel

A continuous linear map restricts to an injection from the orthogonal
complement of its kernel into its range. If the domain is complete,
orthogonal decomposition shows that the restriction is onto the range,
giving a linear equivalence. If the range is also complete, this is a
continuous linear equivalence.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
-/

public section

noncomputable section

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [RCLike 𝕜]
section

variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Restrict `K` to `K.kerᗮ` and reinterpret the codomain inside `K.range`. -/
@[expose]
def kerOrthogonalRangeRestrict (K : H₁ →L[𝕜] H₂) : K.kerᗮ →L[𝕜] K.range :=
  K.rangeRestrict.comp K.kerᗮ.subtypeL

/-- On the kernel complement, the range-valued restriction has the same ambient value as `K`. -/
@[simp]
theorem kerOrthogonalRangeRestrict_apply
    (K : H₁ →L[𝕜] H₂) (x : K.kerᗮ) :
    (K.kerOrthogonalRangeRestrict x : H₂) = K x := by
  simp [kerOrthogonalRangeRestrict]

/-- The restriction of `K` to its kernel complement has trivial kernel. -/
theorem kerOrthogonalRangeRestrict_ker_eq_bot
    (K : H₁ →L[𝕜] H₂) :
    K.kerOrthogonalRangeRestrict.ker = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro x y hxy
  have hxy_map : K (x : H₁) = K (y : H₁) := by
    simpa using
      congrArg (fun z : K.range ↦ (z : H₂)) hxy
  have hsub : K.kerOrthogonalRangeRestrict (x - y) = 0 := by
    ext
    simp [hxy_map]
  have hsub_map : K ((x - y : K.kerᗮ) : H₁) = 0 := by
    simpa using congrArg (fun z : K.range ↦ (z : H₂)) hsub
  have hsub_mem :
      (((x - y : K.kerᗮ) : H₁) ∈ (K.ker ⊓ K.kerᗮ : Submodule 𝕜 H₁)) :=
    ⟨LinearMap.mem_ker.mpr hsub_map, (x - y).property⟩
  have hsub_bot : (((x - y : K.kerᗮ) : H₁) ∈ (⊥ : Submodule 𝕜 H₁)) := by
    simpa [(Submodule.orthogonal_disjoint K.ker).eq_bot] using hsub_mem
  have hsub_zero : (x - y : K.kerᗮ) = 0 := by
    ext
    simpa using hsub_bot
  exact sub_eq_zero.mp hsub_zero

end

variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- If the domain is complete, `K` maps its kernel complement onto its range. -/
theorem kerOrthogonalRangeRestrict_range_eq_top
    (K : H₁ →L[𝕜] H₂) :
    K.kerOrthogonalRangeRestrict.range = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  rcases y.property with ⟨x, hx⟩
  refine ⟨⟨x - K.ker.starProjection x, K.ker.sub_starProjection_mem_orthogonal x⟩, ?_⟩
  ext
  calc
    (K.kerOrthogonalRangeRestrict
        ⟨x - K.ker.starProjection x, K.ker.sub_starProjection_mem_orthogonal x⟩ : H₂)
        = K (x - K.ker.starProjection x) := by
            simp
    _ = K x - K (K.ker.starProjection x) := by
          rw [map_sub]
    _ = K x := by
          have hproj : K (K.ker.starProjection x) = 0 := by
            exact LinearMap.mem_ker.mp (K.ker.starProjection_apply_mem x)
          simp [hproj]
    _ = y := by
          exact hx

/-- If the domain is complete, `K` gives a bijection from its kernel complement onto its range. -/
theorem kerOrthogonalRangeRestrict_bijective
    (K : H₁ →L[𝕜] H₂) :
    Function.Bijective K.kerOrthogonalRangeRestrict :=
  ⟨LinearMap.ker_eq_bot.1 (K.kerOrthogonalRangeRestrict_ker_eq_bot),
    LinearMap.range_eq_top.1 (K.kerOrthogonalRangeRestrict_range_eq_top)⟩

/-- If the domain and range of `K` are complete, its restriction to the kernel complement
is a continuous linear equivalence onto the range. -/
@[expose]
noncomputable def kerOrthogonalRangeContinuousEquiv
    (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] :
    K.kerᗮ ≃L[𝕜] K.range :=
  ContinuousLinearEquiv.ofBijective K.kerOrthogonalRangeRestrict
    (K.kerOrthogonalRangeRestrict_ker_eq_bot)
    (K.kerOrthogonalRangeRestrict_range_eq_top)

/-- If the domain is complete, `K` identifies its kernel complement with its range
by a linear equivalence. -/
@[expose]
noncomputable def kerOrthogonalEquivRange (K : H₁ →L[𝕜] H₂) : K.kerᗮ ≃ₗ[𝕜] K.range :=
  LinearEquiv.ofBijective K.kerOrthogonalRangeRestrict
    (kerOrthogonalRangeRestrict_bijective K)

/-- `kerOrthogonalEquivRange` acts by applying `K` on `K.kerᗮ`. -/
theorem kerOrthogonalEquivRange_apply
    (K : H₁ →L[𝕜] H₂) (x : K.kerᗮ) :
    K.kerOrthogonalEquivRange x = K.kerOrthogonalRangeRestrict x := by
  simp [kerOrthogonalEquivRange]

/-- Applying the restricted map to the inverse image recovers the original element of `K.range`. -/
theorem kerOrthogonalEquivRange_symm_apply
    (K : H₁ →L[𝕜] H₂) (y : K.range) :
    K.kerOrthogonalRangeRestrict (K.kerOrthogonalEquivRange.symm y) = y := by
  simpa [K.kerOrthogonalEquivRange_apply] using K.kerOrthogonalEquivRange.apply_symm_apply y

end ContinuousLinearMap
