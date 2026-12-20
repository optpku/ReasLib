/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang, Zaiwen Wen
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.OrthogonalRange
public import ReasLib.Analysis.InnerProductSpace.LeastSquares

/-!
# Bounded pseudoinverses

For a continuous linear map with complete domain and range, the bounded pseudoinverse
projects a datum onto the range and inverts the map on the orthogonal complement of its kernel.
It selects a least-squares solution of minimum norm for every datum.
-/

public section

noncomputable section

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- For a complete domain and range, the bounded pseudoinverse projects onto `K.range`
and inverts `K` on `K.kerᗮ`. It annihilates `K.rangeᗮ`. -/
@[expose]
noncomputable def pseudoInverse (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] : H₂ →L[𝕜] H₁ :=
  (K.kerᗮ : Submodule 𝕜 H₁).subtypeL.comp
    ((kerOrthogonalRangeContinuousEquiv K).symm.toContinuousLinearMap.comp
      K.range.orthogonalProjectionOnto)

/-- `K.pseudoInverse` applies the inverse of
`kerOrthogonalRangeContinuousEquiv K` to the orthogonal projection onto `K.range`. -/
theorem pseudoInverse_apply
    (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] (g : H₂) :
    K.pseudoInverse g =
      (((kerOrthogonalRangeContinuousEquiv K).symm (K.range.orthogonalProjectionOnto g) :
        K.kerᗮ) : H₁) :=
  rfl

/-- Applying `K` to `K.pseudoInverse g` recovers the orthogonal
projection of `g` onto `K.range`. -/
private theorem map_pseudoInverse
    (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] (g : H₂) :
    K (K.pseudoInverse g) = K.range.orthogonalProjectionOnto g := by
  rw [pseudoInverse_apply]
  rw [← K.kerOrthogonalRangeRestrict_apply]
  exact congrArg (fun y : K.range ↦ (y : H₂))
    ((kerOrthogonalRangeContinuousEquiv K).apply_symm_apply (K.range.orthogonalProjectionOnto g))

/-- On `K.range`, the bounded pseudoinverse returns the inverse image in `K.kerᗮ`. -/
theorem pseudoInverse_apply_of_mem_range
    (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] {g : H₂} (hg : g ∈ K.range) :
    K.pseudoInverse g = (K.kerOrthogonalEquivRange.symm ⟨g, hg⟩ : H₁) := by
  have hproj : K.range.orthogonalProjectionOnto g = ⟨g, hg⟩ := by
    simpa using (K.range.orthogonalProjectionOnto_mem_subspace_eq_self ⟨g, hg⟩)
  have hpker : K.pseudoInverse g ∈ K.kerᗮ := by
    rw [pseudoInverse_apply]
    exact ((kerOrthogonalRangeContinuousEquiv K).symm (K.range.orthogonalProjectionOnto g)).property
  let x : K.kerᗮ := ⟨K.pseudoInverse g, hpker⟩
  have hx : K.kerOrthogonalRangeRestrict x = ⟨g, hg⟩ := by
    ext
    simpa [x, hproj] using (map_pseudoInverse K g)
  have hx_eq : x = K.kerOrthogonalEquivRange.symm ⟨g, hg⟩ := by
    apply K.kerOrthogonalEquivRange.injective
    calc
      K.kerOrthogonalRangeRestrict x = ⟨g, hg⟩ := hx
      _ = K.kerOrthogonalRangeRestrict (K.kerOrthogonalEquivRange.symm ⟨g, hg⟩) := by
            symm
            exact K.kerOrthogonalEquivRange_symm_apply ⟨g, hg⟩
  exact congrArg (fun z : K.kerᗮ ↦ (z : H₁)) hx_eq

/-- On `K.rangeᗮ`, the bounded pseudoinverse vanishes. -/
theorem pseudoInverse_apply_of_mem_orthogonal
    (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] {g : H₂} (hg : g ∈ K.rangeᗮ) :
    K.pseudoInverse g = 0 := by
  have hproj : K.range.orthogonalProjectionOnto g = 0 :=
    K.range.orthogonalProjectionOnto_apply_of_mem_orthogonal hg
  have hpker : K.pseudoInverse g ∈ K.kerᗮ := by
    rw [pseudoInverse_apply]
    exact ((kerOrthogonalRangeContinuousEquiv K).symm (K.range.orthogonalProjectionOnto g)).property
  let x : K.kerᗮ := ⟨K.pseudoInverse g, hpker⟩
  have hx : K.kerOrthogonalRangeRestrict x = 0 := by
    ext
    simpa [x, hproj] using (map_pseudoInverse K g)
  have hx_eq : x = 0 := by
    apply K.kerOrthogonalEquivRange.injective
    calc
      K.kerOrthogonalRangeRestrict x = 0 := hx
      _ = K.kerOrthogonalRangeRestrict (0 : K.kerᗮ) := by simp
  exact congrArg (fun z : K.kerᗮ ↦ (z : H₁)) hx_eq

/-- The bounded pseudoinverse selects a least-squares minimum-norm solution for each datum. -/
theorem isLeastSquaresMinimumNormSolution_pseudoInverse
    (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] (g : H₂) :
    K.IsLeastSquaresMinimumNormSolution g (K.pseudoInverse g) := by
  rw [K.isLeastSquaresMinimumNormSolution_iff]
  have hmap : K (K.pseudoInverse g) = K.range.orthogonalProjectionOnto g :=
    map_pseudoInverse K g
  have hls : K.IsLeastSquaresSolution g (K.pseudoInverse g) := by
    rw [K.isLeastSquaresSolution_iff]
    intro h
    have hbdd : BddBelow (Set.range fun s : K.range ↦ ‖g - s‖) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact norm_nonneg _
    calc
      ‖K (K.pseudoInverse g) - g‖ = ‖g - K.range.starProjection g‖ := by
        rw [hmap, Submodule.starProjection_apply, norm_sub_rev]
      _ = ⨅ s : K.range, ‖g - s‖ := K.range.starProjection_minimal g
      _ ≤ ‖g - (⟨K h, ⟨h, rfl⟩⟩ : K.range)‖ := by
        exact ciInf_le hbdd ⟨K h, ⟨h, rfl⟩⟩
      _ = ‖K h - g‖ := by
        rw [norm_sub_rev]
  refine ⟨hls, ?_⟩
  intro h hh
  have hpker : K.pseudoInverse g ∈ K.kerᗮ := by
    rw [pseudoInverse_apply]
    exact ((kerOrthogonalRangeContinuousEquiv K).symm (K.range.orthogonalProjectionOnto g)).property
  have hmem :
      h ∈ AffineSubspace.mk' (K.pseudoInverse g) K.ker :=
    (K.isLeastSquaresSolution_iff_mem_affineSubspace
      (g := g) (f_ls := K.pseudoInverse g) (f := h) hls).1 hh
  rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.sub_mem_ker_iff] at hmem
  have hkernel : h - K.pseudoInverse g ∈ K.ker := by
    rw [LinearMap.mem_ker, map_sub]
    simp [hmem]
  have hprojection : K.kerᗮ.starProjection h = K.pseudoInverse g := by
    apply Submodule.eq_starProjection_of_mem_orthogonal (K := K.kerᗮ)
    · exact hpker
    · exact K.ker.le_orthogonal_orthogonal hkernel
  calc
    ‖K.pseudoInverse g‖ = ‖K.kerᗮ.starProjection h‖ := by
      rw [hprojection]
    _ ≤ ‖h‖ := K.kerᗮ.norm_starProjection_apply_le h

variable [CompleteSpace H₂]

/-- The bounded pseudoinverse for an operator with closed range between complete
inner product spaces. -/
@[expose]
noncomputable def pseudoInverseOfClosedRange
    (K : H₁ →L[𝕜] H₂) (hclosed : IsClosed (Set.range K)) : H₂ →L[𝕜] H₁ :=
  @pseudoInverse _ _ _ _ _ _ _ _ _ K hclosed.completeSpace_coe

/-- On `K.range`, the closed-range bounded pseudoinverse returns the inverse image in `K.kerᗮ`. -/
theorem pseudoInverseOfClosedRange_apply_of_mem_range
    (K : H₁ →L[𝕜] H₂) (hclosed : IsClosed (Set.range K)) {g : H₂} (hg : g ∈ K.range) :
    K.pseudoInverseOfClosedRange hclosed g =
      (K.kerOrthogonalEquivRange.symm ⟨g, hg⟩ : H₁) := by
  exact @pseudoInverse_apply_of_mem_range _ _ _ _ _ _ _ _ _ K hclosed.completeSpace_coe g hg

/-- With closed range, the canonical bounded pseudoinverse selects the least-squares
minimum-norm solution for every datum. -/
theorem isLeastSquaresMinimumNormSolution_pseudoInverseOfClosedRange
    (K : H₁ →L[𝕜] H₂) (hclosed : IsClosed (Set.range K)) (g : H₂) :
    K.IsLeastSquaresMinimumNormSolution g (K.pseudoInverseOfClosedRange hclosed g) := by
  exact @isLeastSquaresMinimumNormSolution_pseudoInverse _ _ _ _ _ _ _ _ _ K
    hclosed.completeSpace_coe g

end ContinuousLinearMap
