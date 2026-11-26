module

public import ReasLib.Analysis.InnerProductSpace.OrthogonalRange
public import ReasLib.Analysis.InnerProductSpace.LeastSquares
import all ReasLib.Analysis.InnerProductSpace.OrthogonalRange
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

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

/-- For a complete domain, `f` is a least-squares minimum-norm solution exactly when
`g` has an orthogonal range component and `f` is its inverse image under
`ContinuousLinearMap.kerOrthogonalEquivRange`. -/
theorem leastSquaresMinimumNormSolution_iff_exists_rangeComponent
    (K : H₁ →L[𝕜] H₂) {g : H₂} {f : H₁} :
    K.IsLeastSquaresMinimumNormSolution g f ↔
      ∃ y : K.range, g - y ∈ K.rangeᗮ ∧ f = (K.kerOrthogonalEquivRange.symm y : H₁) := by
  constructor
  · intro hmin
    -- The least-squares residual gives the orthogonal range component of `g`.
    have hls : K.IsLeastSquaresSolution g f := hmin.leastSquares
    have hresidual : g - K f ∈ K.rangeᗮ :=
      (K.isLeastSquaresSolution_iff_residual_mem_rangeOrthogonal g f).1 hls
    have hfker : f ∈ K.kerᗮ :=
      K.leastSquaresMinimumNormSolution_mem_kerOrthogonal hmin
    let y : K.range := ⟨K f, ⟨f, rfl⟩⟩
    have hy_eq : K.kerOrthogonalEquivRange ⟨f, hfker⟩ = y := by
      ext
      simp [y, K.kerOrthogonalEquivRange_apply]
    have hsymm : K.kerOrthogonalEquivRange.symm y = ⟨f, hfker⟩ := by
      simpa using (congrArg K.kerOrthogonalEquivRange.symm hy_eq).symm
    refine ⟨y, ?_, ?_⟩
    · simpa [y] using hresidual
    · simpa using (congrArg (fun x : K.kerᗮ ↦ (x : H₁)) hsymm).symm
  · rintro ⟨y, hresidual, hf_eq⟩
    -- Recover the least-squares property from the orthogonal decomposition of `g`.
    have hfker : f ∈ K.kerᗮ := by
      rw [hf_eq]
      exact (K.kerOrthogonalEquivRange.symm y).property
    have hKf : K f = y := by
      have hrestrict :
          K.kerOrthogonalRangeRestrict (K.kerOrthogonalEquivRange.symm y) = y :=
        K.kerOrthogonalEquivRange_symm_apply y
      have hmap :
          K (((K.kerOrthogonalEquivRange.symm y : K.kerᗮ) : H₁)) = (y : H₂) := by
        simpa using congrArg (fun z : K.range ↦ (z : H₂)) hrestrict
      simpa [hf_eq] using hmap
    have hls_f : K.IsLeastSquaresSolution g f := by
      refine (K.isLeastSquaresSolution_iff_residual_mem_rangeOrthogonal g f).2 ?_
      simpa [hKf] using hresidual
    refine ⟨hls_f, ?_⟩
    intro h hh
    -- Any least-squares competitor has the same range image `y`, hence differs from `f` by
    -- a kernel vector and cannot have smaller norm than the projection onto `K.kerᗮ`.
    have hh_residual : g - K h ∈ K.rangeᗮ :=
      (K.isLeastSquaresSolution_iff_residual_mem_rangeOrthogonal g h).1 hh
    have horth_diff : y - K h ∈ K.rangeᗮ := by
      have hsub : (g - K h) - (g - y) ∈ K.rangeᗮ :=
        Submodule.sub_mem _ hh_residual hresidual
      simpa [sub_sub_sub_cancel_left] using hsub
    have hrange_diff : y - K h ∈ K.range := by
      exact K.range.sub_mem y.property ⟨h, rfl⟩
    have hzero : y - K h = 0 := by
      rw [Submodule.mem_orthogonal'] at horth_diff
      exact inner_self_eq_zero.mp (horth_diff _ hrange_diff)
    have hKh : K h = y := (sub_eq_zero.mp hzero).symm
    have hkernel : h - f ∈ K.ker := by
      rw [LinearMap.mem_ker, map_sub]
      simp [hKh, hKf]
    have hprojection : K.kerᗮ.starProjection h = f := by
      apply Submodule.eq_starProjection_of_mem_orthogonal (K := K.kerᗮ)
      · exact hfker
      · exact K.ker.le_orthogonal_orthogonal hkernel
    calc
      ‖f‖ = ‖K.kerᗮ.starProjection h‖ := by rw [hprojection]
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

/-- For complete domain and codomain, a bounded operator selecting a least-squares
minimum-norm solution for every datum exists exactly when `K.range` is closed. In the closed-range direction, the canonical
witness is `ContinuousLinearMap.pseudoInverseOfClosedRange`. -/
theorem exists_bounded_pseudoInverse_iff_isClosed_range
    (K : H₁ →L[𝕜] H₂) :
    (∃ T : H₂ →L[𝕜] H₁, ∀ g : H₂, K.IsLeastSquaresMinimumNormSolution g (T g)) ↔
      IsClosed (Set.range K) := by
  constructor
  · rintro ⟨T, hT⟩
    let P : H₂ →L[𝕜] H₂ := K.comp T
    have hfix_range : ∀ y : H₂, y ∈ K.range → P y = y := by
      intro y hy
      -- The selector theorem forces `P` to fix each vector already in `K.range`.
      rcases (K.leastSquaresMinimumNormSolution_iff_exists_rangeComponent
          (g := y) (f := T y)).1 (hT y) with ⟨yr, hy_residual, hTy⟩
      have hy_minus_yr_range : y - yr ∈ K.range := K.range.sub_mem hy yr.property
      have hy_minus_yr_zero : y - yr = 0 := by
        rw [Submodule.mem_orthogonal'] at hy_residual
        exact inner_self_eq_zero.mp (hy_residual _ hy_minus_yr_range)
      have hyr_eq : yr = ⟨y, hy⟩ := by
        ext
        exact (sub_eq_zero.mp hy_minus_yr_zero).symm
      have hmap_Ty : K (T y) = yr := by
        have hrestrict :
            K.kerOrthogonalRangeRestrict (K.kerOrthogonalEquivRange.symm yr) = yr :=
          K.kerOrthogonalEquivRange_symm_apply yr
        have hmap :
            K (((K.kerOrthogonalEquivRange.symm yr : K.kerᗮ) : H₁)) = (yr : H₂) := by
          simpa using congrArg (fun z : K.range ↦ (z : H₂)) hrestrict
        simpa [hTy] using hmap
      simpa [P, hyr_eq] using hmap_Ty
    have hP_idem : IsIdempotentElem P := by
      -- Idempotence follows because `P g` always lies in `K.range`, where `P` acts as the identity.
      change P.comp P = P
      ext g
      exact hfix_range (P g) ⟨T g, by simp [P]⟩
    have hclosedP : IsClosed (((P.range : Submodule 𝕜 H₂) : Set H₂)) :=
      ContinuousLinearMap.IsIdempotentElem.isClosed_range hP_idem
    have hrange_eq : (((P.range : Submodule 𝕜 H₂) : Set H₂)) = Set.range K := by
      ext y
      change y ∈ Set.range P ↔ y ∈ Set.range K
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨T g, by simp [P]⟩
      · rintro ⟨f, rfl⟩
        exact ⟨K f, hfix_range (K f) ⟨f, rfl⟩⟩
    simpa [hrange_eq] using hclosedP
  · intro hclosed
    exact
      ⟨K.pseudoInverseOfClosedRange hclosed,
        K.isLeastSquaresMinimumNormSolution_pseudoInverseOfClosedRange hclosed⟩

/-- If `K.range` is closed, the canonical bounded selector of least-squares minimum-norm
solutions is `ContinuousLinearMap.pseudoInverseOfClosedRange`. -/
theorem exists_bounded_pseudoInverse_of_isClosed_range
    (K : H₁ →L[𝕜] H₂) (hclosed : IsClosed (Set.range K)) :
    ∃ T : H₂ →L[𝕜] H₁, ∀ g : H₂, K.IsLeastSquaresMinimumNormSolution g (T g) := by
  exact
    ⟨K.pseudoInverseOfClosedRange hclosed,
      K.isLeastSquaresMinimumNormSolution_pseudoInverseOfClosedRange hclosed⟩

/-- If `K.range` is closed, then every datum admits a least-squares minimum-norm solution,
canonically given by `ContinuousLinearMap.pseudoInverseOfClosedRange`. -/
theorem exists_leastSquaresMinimumNormSolution_of_isClosed_range
    (K : H₁ →L[𝕜] H₂) (hclosed : IsClosed (Set.range K)) (g : H₂) :
    ∃ f : H₁, K.IsLeastSquaresMinimumNormSolution g f := by
  exact
    ⟨K.pseudoInverseOfClosedRange hclosed g,
      K.isLeastSquaresMinimumNormSolution_pseudoInverseOfClosedRange hclosed g⟩

end ContinuousLinearMap
