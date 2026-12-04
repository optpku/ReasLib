/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Analysis.InnerProductSpace.OrthogonalRange
public import ReasLib.Analysis.InnerProductSpace.LeastSquares
import all ReasLib.Analysis.InnerProductSpace.OrthogonalRange
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Tactic.TFAE

/-!
# Bounded and partial pseudoinverses

For an operator with complete domain and range, the bounded pseudoinverse
projects the datum onto the range, then inverts the operator on the
orthogonal complement of its kernel. This selects the least-squares
solution of minimum norm. Between Hilbert spaces, a bounded linear
selector for all data exists exactly when the range is closed.

For real Hilbert spaces, the Moore–Penrose condition is expressed by the
normal equation and membership in the kernel complement. The module
relates this condition to projection identities and gives the formula
`(T† T)⁻¹ T†` when the normal operator is invertible.

The algebraic partial pseudoinverse is defined on the sum of the range
and its orthogonal complement. It inverts the range component, vanishes
on the orthogonal component, and agrees with the bounded pseudoinverse
when the range is complete.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 3.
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

section

open scoped InnerProductSpace

variable {𝓗 : Type u} {𝓚 : Type v}
variable [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
variable [NormedAddCommGroup 𝓚] [InnerProductSpace ℝ 𝓚] [CompleteSpace 𝓚]

/-- A bounded operator `T' : 𝓚 →L[ℝ] 𝓗` is the Moore-Penrose inverse of `T` when each `T' y`
lies in `(ker T)ᗮ` and solves the normal equation `T* T x = T* y`. -/
class IsMoorePenroseInverse (T : 𝓗 →L[ℝ] 𝓚) (T' : 𝓚 →L[ℝ] 𝓗) : Prop where
  mem_orthogonalKer : ∀ y : 𝓚, T' y ∈ T.kerᗮ
  normalEquation : ∀ y : 𝓚, adjoint T (T (T' y)) = adjoint T y

/-- If the range of `T` is complete, its bounded pseudoinverse takes values in the kernel
complement and satisfies the normal equation for every datum. -/
instance instIsMoorePenroseInversePseudoInverse (T : 𝓗 →L[ℝ] 𝓚) [CompleteSpace T.range] :
    IsMoorePenroseInverse T T.pseudoInverse where
  mem_orthogonalKer y :=
    T.leastSquaresMinimumNormSolution_mem_kerOrthogonal
      (T.isLeastSquaresMinimumNormSolution_pseudoInverse y)
  normalEquation y :=
    (T.isLeastSquaresSolution_iff_normalEquation y (T.pseudoInverse y)).1
      (T.isLeastSquaresMinimumNormSolution_pseudoInverse y).leastSquares

private noncomputable abbrev normalEquationInverseCompAdjoint (T : 𝓗 →L[ℝ] 𝓚) :
    𝓚 →L[ℝ] 𝓗 :=
  (T.adjoint ∘L T).inverse ∘L T.adjoint

private lemma normalOperator_ker_eq_bot (T : 𝓗 →L[ℝ] 𝓚)
    [Fact (IsUnit (T.adjoint ∘L T))] :
    (T.adjoint ∘L T).ker = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 ?_
  intro x hx
  have hcancel :
      (T.adjoint ∘L T).inverse ((T.adjoint ∘L T) x) = x := by
    simpa only [ringInverse_eq_inverse, mul_def, comp_apply, one_def, id_apply] using
      congrArg (fun A : 𝓗 →L[ℝ] 𝓗 ↦ A x)
        (Ring.inverse_mul_cancel (T.adjoint ∘L T) (Fact.out : IsUnit (T.adjoint ∘L T)))
  calc
    x = (T.adjoint ∘L T).inverse ((T.adjoint ∘L T) x) := hcancel.symm
    _ = (T.adjoint ∘L T).inverse 0 := by
      exact congrArg ((T.adjoint ∘L T).inverse) hx
    _ = 0 := by simp

private lemma ker_eq_bot_of_isUnit_normalOperator (T : 𝓗 →L[ℝ] 𝓚)
    [Fact (IsUnit (T.adjoint ∘L T))] :
    T.ker = ⊥ := by
  rw [← ker_adjoint_comp_self]
  exact normalOperator_ker_eq_bot T

private lemma normalEquationPseudoinverse_mem_orthogonalKer (T : 𝓗 →L[ℝ] 𝓚)
    [Fact (IsUnit (T.adjoint ∘L T))] (y : 𝓚) :
    normalEquationInverseCompAdjoint T y ∈ T.kerᗮ := by
  rw [ker_eq_bot_of_isUnit_normalOperator T]
  simp

/-- If `T.adjoint ∘L T` is a unit, then `(T.adjoint ∘L T).inverse ∘L T.adjoint` is the
Moore-Penrose inverse of the continuous linear map `T` between real Hilbert spaces. -/
theorem isMoorePenroseInverse_normalEquation
    (T : 𝓗 →L[ℝ] 𝓚) [Fact (IsUnit (T.adjoint ∘L T))] :
    IsMoorePenroseInverse T ((T.adjoint ∘L T).inverse ∘L T.adjoint) := by
  refine ⟨?_, ?_⟩
  · exact normalEquationPseudoinverse_mem_orthogonalKer T
  · intro y
    have hcomp :
        (T.adjoint ∘L T) ∘L normalEquationInverseCompAdjoint T = T.adjoint := by
      have hcancel :
          (T.adjoint ∘L T) ∘L (T.adjoint ∘L T).inverse = (1 : 𝓗 →L[ℝ] 𝓗) := by
        simpa only [ringInverse_eq_inverse, mul_def] using
          Ring.mul_inverse_cancel (T.adjoint ∘L T) (Fact.out : IsUnit (T.adjoint ∘L T))
      rw [normalEquationInverseCompAdjoint, ← comp_assoc, hcancel, one_def, id_comp]
    exact congrArg (fun A : 𝓚 →L[ℝ] 𝓗 ↦ A y) hcomp

/-- Registers the normal-equation formula for the Moore-Penrose inverse when
`T.adjoint ∘L T` is a unit. -/
instance instIsMoorePenroseInverseNormalEquation (T : 𝓗 →L[ℝ] 𝓚) [Fact (IsUnit (T.adjoint ∘L T))] :
    IsMoorePenroseInverse T ((T.adjoint ∘L T).inverse ∘L T.adjoint) :=
  isMoorePenroseInverse_normalEquation T

omit [CompleteSpace 𝓚] in
/-- Each point in `range T` has a preimage lying in `(ker T)ᗮ`. -/
private lemma exists_orthogonalKer_preimage_of_mem_range (T : 𝓗 →L[ℝ] 𝓚) {y : 𝓚}
    (hy : y ∈ T.range) :
    ∃ x ∈ T.kerᗮ, T x = y := by
  let yr : T.range := ⟨y, hy⟩
  let x := T.kerOrthogonalEquivRange.symm yr
  refine ⟨(x : 𝓗), x.property, ?_⟩
  calc
    T x = (T.kerOrthogonalRangeRestrict x : 𝓚) :=
      (T.kerOrthogonalRangeRestrict_apply x).symm
    _ = y := congrArg (fun z : T.range ↦ (z : 𝓚)) (T.kerOrthogonalEquivRange_symm_apply yr)

/-- Under the Moore-Penrose normal equation, `T ∘L T'` is the orthogonal projection onto
`range T`. -/
private lemma comp_apply_eq_closedRangeProjection_of_isMoorePenroseInverse
    (T : 𝓗 →L[ℝ] 𝓚) (T' : 𝓚 →L[ℝ] 𝓗)
    (hT_closed : IsClosed (T.range : Set 𝓚))
    (hmp : IsMoorePenroseInverse T T') (y : 𝓚) :
    T (T' y) = closedRangeProjection T hT_closed y := by
  -- The normal equation is exactly the characterization of the closed-range projection.
  exact
    (eq_closedRangeProjection_iff_normal_equation T hT_closed y (T' y)).2 (hmp.normalEquation y)

/-- If the two compositions are the orthogonal projections onto the respective ranges,
`ker T` is the orthogonal complement of `range T'`. -/
private lemma ker_eq_orthogonal_tilde_range_of_projection_conditions
    (T : 𝓗 →L[ℝ] 𝓚) (T' : 𝓚 →L[ℝ] 𝓗)
    (hT_closed : IsClosed (T.range : Set 𝓚))
    (hT'_closed : IsClosed (T'.range : Set 𝓗))
    (hproj : T ∘L T' = closedRangeProjection T hT_closed ∧
      T' ∘L T = closedRangeProjection T' hT'_closed) :
    T.ker = T'.rangeᗮ := by
  ext x
  have hprojection := @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ 𝓗 _ _ _ T'.range
    hT'_closed.completeSpace_coe
  have hzero_iff : ∀ z : 𝓗, closedRangeProjection T' hT'_closed z = 0 ↔ z ∈ T'.rangeᗮ :=
    fun z ↦ @Submodule.starProjection_apply_eq_zero_iff ℝ 𝓗 _ _ _ T'.range hprojection z
  constructor
  · intro hx
    -- Kernel vectors are annihilated by the projector onto `range T'`, hence lie in its
    -- orthogonal complement.
    have hzero : closedRangeProjection T' hT'_closed x = 0 := by
      have hrev :=
        congrArg (fun f : 𝓗 →L[ℝ] 𝓗 ↦ f x) hproj.2
      have hx_zero : T x = 0 := (LinearMap.mem_ker).1 hx
      calc
        closedRangeProjection T' hT'_closed x = T' (T x) := by simpa using hrev.symm
        _ = 0 := by simp [hx_zero]
    exact (hzero_iff x).1 hzero
  · intro hx
    -- Conversely, if the projector onto `range T'` kills `x`, then `T' (T x) = 0`.
    have hzero' : T' (T x) = 0 := by
      have hz := (hzero_iff x).2 hx
      have hrev :=
        congrArg (fun f : 𝓗 →L[ℝ] 𝓗 ↦ f x) hproj.2
      exact hrev.trans hz
    -- Evaluating `T ∘L T' = P_{range T}` at `T x` gives the identity `T x = T (T' (T x))`.
    have hTx : T x = T (T' (T x)) := by
      have hcomp :=
        congrArg (fun f : 𝓚 →L[ℝ] 𝓚 ↦ f (T x)) hproj.1
      have hself : closedRangeProjection T hT_closed (T x) = T x := by
        exact closedRangeProjection_eq_self_of_mem_range T hT_closed ⟨x, rfl⟩
      simpa [hself] using hcomp.symm
    have hx_zero : T x = 0 := by
      simpa [hzero'] using hTx
    exact (LinearMap.mem_ker).2 hx_zero

/-- If the two compositions are the orthogonal projections onto the respective closed ranges,
`range T'` is exactly `(ker T)ᗮ`. -/
private lemma range_eq_orthogonal_ker_of_projection_conditions
    (T : 𝓗 →L[ℝ] 𝓚) (T' : 𝓚 →L[ℝ] 𝓗)
    (hT_closed : IsClosed (T.range : Set 𝓚))
    (hT'_closed : IsClosed (T'.range : Set 𝓗))
    (hproj : T ∘L T' = closedRangeProjection T hT_closed ∧
      T' ∘L T = closedRangeProjection T' hT'_closed) :
    T'.range = T.kerᗮ := by
  have hker :
      T.ker = T'.rangeᗮ :=
    ker_eq_orthogonal_tilde_range_of_projection_conditions T T' hT_closed hT'_closed hproj
  ext x
  constructor
  · intro hx
    -- Every vector in `range T'` lies in the double orthogonal of `range T'`.
    rw [hker]
    exact Submodule.le_orthogonal_orthogonal (T'.range : Submodule ℝ 𝓗) hx
  · intro hx
    -- Closedness of `range T'` identifies its double orthogonal with itself.
    rw [hker] at hx
    have hclosure : (T'.range : Submodule ℝ 𝓗).topologicalClosure = T'.range := by
      exact IsClosed.submodule_topologicalClosure_eq hT'_closed
    have hx' : x ∈ (T'.range : Submodule ℝ 𝓗).topologicalClosure := by
      simpa [Submodule.orthogonal_orthogonal_eq_closure, hclosure] using hx
    simpa [hclosure] using hx'

-- Proof sketch: `(i) → (ii)` uses the normal equation and orthogonality to the kernel;
-- `(ii) → (iii)` combines those projection equalities with the orthogonal decompositions along
-- `T.kerᗮ` and `T.rangeᗮ`; `(iii) → (i)` decomposes each `y` into its `range T` and `T.rangeᗮ`
-- components and uses the normal-equation characterization in `IsMoorePenroseInverse`.
/-- For bounded operators `T : 𝓗 →L[ℝ] 𝓚` and `T' : 𝓚 →L[ℝ] 𝓗` with closed
ranges, the following are equivalent: (i) `T'` is the Moore-Penrose inverse of `T`; (ii)
`T ∘L T'` and `T' ∘L T` are the orthogonal projections onto `range T` and `range T'`; (iii)
`T' ∘L T` is the identity on `T.kerᗮ` and `T'` vanishes on `T.rangeᗮ`. -/
theorem isMoorePenroseInverse_tfae_projection_and_orthogonal_conditions
    (T : 𝓗 →L[ℝ] 𝓚) (T' : 𝓚 →L[ℝ] 𝓗)
    (hT_closed : IsClosed (T.range : Set 𝓚))
    (hT'_closed : IsClosed (T'.range : Set 𝓗)) :
    List.TFAE
      [IsMoorePenroseInverse T T',
        T ∘L T' = closedRangeProjection T hT_closed ∧
          T' ∘L T = closedRangeProjection T' hT'_closed,
        (∀ x ∈ T.kerᗮ, T' (T x) = x) ∧
          ∀ y ∈ T.rangeᗮ, T' y = 0] := by
  tfae_have 1 → 2 := by
    intro hmp
    refine ⟨?_, ?_⟩
    · -- Clause `(i) → (ii)`, first projection identity: the normal equation identifies
      -- `T (T' y)` with the orthogonal projection of `y` onto `range T`.
      ext y
      exact comp_apply_eq_closedRangeProjection_of_isMoorePenroseInverse T T' hT_closed hmp y
    · -- Clause `(i) → (ii)`, second projection identity: `T' (T x)` is the orthogonal
      -- projection of `x` onto `range T'`.
      ext x
      have hker_mem : x - T' (T x) ∈ T.ker := by
        have hcompTx :
            T (T' (T x)) = closedRangeProjection T hT_closed (T x) := by
          exact comp_apply_eq_closedRangeProjection_of_isMoorePenroseInverse T T' hT_closed hmp
            (T x)
        have hself : closedRangeProjection T hT_closed (T x) = T x := by
          exact closedRangeProjection_eq_self_of_mem_range T hT_closed ⟨x, rfl⟩
        have hzero : T (x - T' (T x)) = 0 := by
          simpa [map_sub, hself] using congrArg (fun z : 𝓚 ↦ T x - z) hcompTx
        exact (LinearMap.mem_ker).2 hzero
      have hker_orth : x - T' (T x) ∈ T.kerᗮᗮ := by
        exact Submodule.le_orthogonal_orthogonal T.ker hker_mem
      have horth : x - T' (T x) ∈ (T'.range : Submodule ℝ 𝓗)ᗮ := by
        rw [Submodule.mem_orthogonal']
        intro z hz
        rcases hz with ⟨y, rfl⟩
        exact
          (Submodule.mem_orthogonal' (T.kerᗮ) (x - T' (T x))).1 hker_orth
            (T' y) (hmp.mem_orthogonalKer y)
      have hmem : T' (T x) ∈ (T'.range : Submodule ℝ 𝓗) := by
        exact ⟨T x, rfl⟩
      have hprojection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ 𝓗 _ _ _ T'.range
          hT'_closed.completeSpace_coe
      exact (@Submodule.eq_starProjection_of_mem_orthogonal ℝ 𝓗 _ _ _ T'.range hprojection
        x (T' (T x)) hmem horth).symm
  tfae_have 2 → 3 := by
    intro hproj
    refine ⟨?_, ?_⟩
    · -- Clause `(ii) → (iii)`: identify `range T'` with `(ker T)ᗮ`, then the projector acts as
      -- the identity there.
      intro x hx
      have hrange : T'.range = T.kerᗮ :=
        range_eq_orthogonal_ker_of_projection_conditions T T' hT_closed hT'_closed hproj
      have hx_range : x ∈ T'.range := by
        simpa [hrange] using hx
      have hself : closedRangeProjection T' hT'_closed x = x := by
        exact closedRangeProjection_eq_self_of_mem_range T' hT'_closed hx_range
      have hrev :=
        congrArg (fun f : 𝓗 →L[ℝ] 𝓗 ↦ f x) hproj.2
      simpa [hself] using hrev
    · -- Clause `(ii) → (iii)`: factor `T'` through the projection onto `range T`.
      intro y hy
      have hy_mem : T' y ∈ T'.range := by
        exact ⟨y, rfl⟩
      have hself' : closedRangeProjection T' hT'_closed (T' y) = T' y := by
        exact closedRangeProjection_eq_self_of_mem_range T' hT'_closed hy_mem
      have hrev :=
        congrArg (fun f : 𝓗 →L[ℝ] 𝓗 ↦ f (T' y)) hproj.2
      have hcomp :=
        congrArg (fun f : 𝓚 →L[ℝ] 𝓚 ↦ f y) hproj.1
      have hcomp' : T (T' y) = closedRangeProjection T hT_closed y := by
        simpa using hcomp
      have hfactor : T' y = T' (closedRangeProjection T hT_closed y) := by
        calc
          T' y = T' (T (T' y)) := by
            simpa [hself'] using hrev.symm
          _ = T' (closedRangeProjection T hT_closed y) := by
            rw [hcomp']
      rw [hfactor, closedRangeProjection_eq_zero_of_mem_orthogonalRange T hT_closed hy, map_zero]
  tfae_have 3 → 1 := by
    intro horth
    have hy : ∀ y : 𝓚,
        T' y ∈ T.kerᗮ ∧ adjoint T (T (T' y)) = adjoint T y := by
      intro y
      let p := closedRangeProjection T hT_closed y
      have hp_mem : p ∈ T.range := by
        exact closedRangeProjection_mem_range T hT_closed y
      have hres : y - p ∈ T.rangeᗮ := by
        -- The residual from the orthogonal projection lies in the orthogonal complement of
        -- `range T`.
        exact @Submodule.sub_starProjection_mem_orthogonal ℝ 𝓚 _ _ _ T.range
          (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ 𝓚 _ _ _ T.range
            hT_closed.completeSpace_coe) y
      rcases exists_orthogonalKer_preimage_of_mem_range T hp_mem with ⟨x₁, hx₁_orth, hx₁_eq⟩
      have hTp : T' p = x₁ := by
        -- On `(ker T)ᗮ`, the composition `T' ∘L T` is the identity.
        simpa [hx₁_eq] using horth.1 x₁ hx₁_orth
      have hTr : T' (y - p) = 0 := by
        -- On `T.rangeᗮ`, the operator `T'` vanishes.
        exact horth.2 (y - p) hres
      have hpdecomp : p + (y - p) = y := by
        simp [sub_eq_add_neg, add_left_comm]
      have hsplit : T' y = x₁ := by
        -- Decompose `y` into its projected and orthogonal components and apply the two clauses of
        -- condition `(iii)`.
        calc
          T' y = T' (p + (y - p)) := by rw [hpdecomp]
          _ = T' p + T' (y - p) := by rw [map_add]
          _ = x₁ + 0 := by rw [hTp, hTr]
          _ = x₁ := by simp
      have hproj : T (T' y) = p := by
        simpa [hsplit] using hx₁_eq
      refine ⟨?_, ?_⟩
      · -- The decomposition shows `T' y` lies in `(ker T)ᗮ`.
        simpa [hsplit] using hx₁_orth
      · -- The projection identity recovers the normal equation.
        exact
          (eq_closedRangeProjection_iff_normal_equation T hT_closed y (T' y)).1
            (by simpa [p] using hproj)
    refine ⟨?_, ?_⟩
    · intro y
      exact (hy y).1
    · intro y
      exact (hy y).2
  tfae_finish

end

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- The natural domain on which `ContinuousLinearMap.partialPseudoInverse` can be defined without
assuming `K.range` is complete. -/
private abbrev partialPseudoInverseDomain
    (K : H₁ →L[𝕜] H₂) : Submodule 𝕜 H₂ :=
  K.range ⊔ K.rangeᗮ

/-- The copy of `K.range` inside the natural domain of `K.partialPseudoInverse`. -/
private abbrev rangeInPartialPseudoInverseDomain
    (K : H₁ →L[𝕜] H₂) : Submodule 𝕜 (partialPseudoInverseDomain K) :=
  K.range.submoduleOf (partialPseudoInverseDomain K)

/-- The copy of `K.rangeᗮ` inside the natural domain of `K.partialPseudoInverse`. -/
private abbrev orthogonalInPartialPseudoInverseDomain
    (K : H₁ →L[𝕜] H₂) : Submodule 𝕜 (partialPseudoInverseDomain K) :=
  K.rangeᗮ.submoduleOf (partialPseudoInverseDomain K)

/-- Inside `K.range ⊔ K.rangeᗮ`, the range and its orthogonal complement form a direct-sum
decomposition. -/
private theorem rangeInPartialPseudoInverseDomain_isCompl
    (K : H₁ →L[𝕜] H₂) :
    IsCompl (rangeInPartialPseudoInverseDomain K) (orthogonalInPartialPseudoInverseDomain K) := by
  refine IsCompl.of_eq ?_ ?_
  · ext x
    constructor
    · intro hx
      have hx' : (x : H₂) ∈ K.range ∧ (x : H₂) ∈ K.rangeᗮ := by
        simpa [partialPseudoInverseDomain, rangeInPartialPseudoInverseDomain,
          orthogonalInPartialPseudoInverseDomain, Submodule.submoduleOf] using hx
      rcases hx' with ⟨hx_range, hx_orthogonal⟩
      have hx :
          (x : H₂) ∈ (K.range ⊓ K.rangeᗮ : Submodule 𝕜 H₂) := ⟨hx_range, hx_orthogonal⟩
      have hx_bot : (x : H₂) ∈ (⊥ : Submodule 𝕜 H₂) := by
        simpa [(Submodule.orthogonal_disjoint K.range).eq_bot] using hx
      simpa using hx_bot
    · intro hx
      have hx_zero : x = 0 := by simpa using hx
      subst x
      simp [partialPseudoInverseDomain, rangeInPartialPseudoInverseDomain,
        orthogonalInPartialPseudoInverseDomain, Submodule.submoduleOf]
  · calc
      rangeInPartialPseudoInverseDomain K ⊔ orthogonalInPartialPseudoInverseDomain K
          = (K.range ⊔ K.rangeᗮ).submoduleOf (partialPseudoInverseDomain K) := by
              symm
              exact Submodule.submoduleOf_sup_of_le le_sup_left le_sup_right
      _ = ⊤ := Submodule.submoduleOf_self (partialPseudoInverseDomain K)

/-- Project the natural domain `K.range ⊔ K.rangeᗮ` to its `K.range` summand. -/
private noncomputable def rangeProjectionOnPartialPseudoInverseDomain
    (K : H₁ →L[𝕜] H₂) : partialPseudoInverseDomain K →ₗ[𝕜] K.range :=
  let e : rangeInPartialPseudoInverseDomain K ≃ₗ[𝕜] K.range :=
    Submodule.submoduleOfEquivOfLe le_sup_left
  e.toLinearMap ∘ₗ
    (rangeInPartialPseudoInverseDomain K).projectionOnto
      (orthogonalInPartialPseudoInverseDomain K)
      (rangeInPartialPseudoInverseDomain_isCompl K)

/-- The direct-sum projection on
`K.range ⊔ K.rangeᗮ` fixes vectors already lying in `K.range`. -/
private theorem rangeProjectionOnPartialPseudoInverseDomain_apply_of_mem_range
    (K : H₁ →L[𝕜] H₂) {g : H₂} (hg : g ∈ K.range) :
    K.rangeProjectionOnPartialPseudoInverseDomain ⟨g, Submodule.mem_sup_left hg⟩ = ⟨g, hg⟩ := by
  -- The domain projection keeps the range summand unchanged.
  have hx :
      (⟨g, Submodule.mem_sup_left hg⟩ : partialPseudoInverseDomain K) ∈
        rangeInPartialPseudoInverseDomain K := by
    simpa [partialPseudoInverseDomain, rangeInPartialPseudoInverseDomain, Submodule.submoduleOf]
      using hg
  unfold rangeProjectionOnPartialPseudoInverseDomain
  rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left
    (rangeInPartialPseudoInverseDomain_isCompl K) hx]
  ext
  rfl

/-- The direct-sum projection on
`K.range ⊔ K.rangeᗮ` kills vectors lying in `K.rangeᗮ`. -/
private theorem rangeProjectionOnPartialPseudoInverseDomain_apply_of_mem_orthogonal
    (K : H₁ →L[𝕜] H₂) {g : H₂} (hg : g ∈ K.rangeᗮ) :
    K.rangeProjectionOnPartialPseudoInverseDomain ⟨g, Submodule.mem_sup_right hg⟩ = 0 := by
  -- The range projection annihilates the orthogonal summand.
  have hx :
      (⟨g, Submodule.mem_sup_right hg⟩ : partialPseudoInverseDomain K) ∈
        orthogonalInPartialPseudoInverseDomain K := by
    simpa [partialPseudoInverseDomain, orthogonalInPartialPseudoInverseDomain,
      Submodule.submoduleOf] using hg
  unfold rangeProjectionOnPartialPseudoInverseDomain
  rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_right
    (rangeInPartialPseudoInverseDomain_isCompl K) hx]
  simp

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- The algebraic pseudoinverse of `K` on its natural domain
`K.range ⊔ K.rangeᗮ`, with codomain `K.kerᗮ`. -/
noncomputable def partialPseudoInverse
    (K : H₁ →L[𝕜] H₂) : ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂) →ₗ[𝕜] K.kerᗮ :=
  K.kerOrthogonalEquivRange.symm ∘ₗ K.rangeProjectionOnPartialPseudoInverseDomain

/-- The restriction of `K.partialPseudoInverse` to `K.range`, viewed as an `H₁`-valued linear
map. -/
@[expose]
noncomputable def partialPseudoInverseOnRange
    (K : H₁ →L[𝕜] H₂) : K.range →ₗ[𝕜] H₁ :=
  K.kerᗮ.subtype ∘ₗ (K.partialPseudoInverse ∘ₗ Submodule.inclusion le_sup_left)

/-- Applying `K` to `K.partialPseudoInverse g` recovers the
`K.range` component of `g`. -/
private theorem kerOrthogonalRangeRestrict_partialPseudoInverse
    (K : H₁ →L[𝕜] H₂) (g : ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂)) :
    K.kerOrthogonalRangeRestrict (K.partialPseudoInverse g) =
      K.rangeProjectionOnPartialPseudoInverseDomain g := by
  -- The restricted map cancels the inverse equivalence used in the definition.
  simpa [ContinuousLinearMap.partialPseudoInverse] using
    K.kerOrthogonalEquivRange_symm_apply (K.rangeProjectionOnPartialPseudoInverseDomain g)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- On the natural pseudoinverse domain, the direct-sum
projection to `K.range` agrees with the orthogonal projection in `H₂`. -/
private theorem rangeProjectionOnPartialPseudoInverseDomain_eq_orthogonalProjectionOnto
    (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range]
    (g : ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂)) :
    K.rangeProjectionOnPartialPseudoInverseDomain g =
      K.range.orthogonalProjectionOnto (g : H₂) := by
  -- Decompose `g` into its range and orthogonal parts and compare the two projections there.
  rcases Submodule.mem_sup.1 g.property with ⟨gr, hgr, go, hgo, hg_eq⟩
  have hdom : gr + go ∈ (K.range ⊔ K.rangeᗮ : Submodule 𝕜 H₂) := by
    exact Submodule.mem_sup.2 ⟨gr, hgr, go, hgo, rfl⟩
  have hsplit :
      (⟨gr + go, hdom⟩ :
          ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂)) =
        ⟨gr, Submodule.mem_sup_left hgr⟩ + ⟨go, Submodule.mem_sup_right hgo⟩ := by
    ext
    simp
  calc
    K.rangeProjectionOnPartialPseudoInverseDomain g
        =
      K.rangeProjectionOnPartialPseudoInverseDomain
          (⟨gr + go, hdom⟩ : ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂)) := by
            congr
            exact Subtype.ext hg_eq.symm
    _ = K.rangeProjectionOnPartialPseudoInverseDomain ⟨gr, Submodule.mem_sup_left hgr⟩ +
          K.rangeProjectionOnPartialPseudoInverseDomain ⟨go, Submodule.mem_sup_right hgo⟩ := by
            rw [hsplit, map_add]
    _ = ⟨gr, hgr⟩ + 0 := by
          rw [rangeProjectionOnPartialPseudoInverseDomain_apply_of_mem_range (K := K) hgr,
            rangeProjectionOnPartialPseudoInverseDomain_apply_of_mem_orthogonal (K := K) hgo]
    _ = ⟨gr, hgr⟩ := by simp
    _ = K.range.orthogonalProjectionOnto (gr + go) := by
          symm
          rw [Submodule.orthogonalProjectionOnto_apply_eq_projectionOnto, map_add,
            Submodule.projectionOnto_apply_of_mem_left K.range.isCompl_orthogonal hgr,
            Submodule.projectionOnto_apply_of_mem_right K.range.isCompl_orthogonal hgo]
          simp
    _ = K.range.orthogonalProjectionOnto (g : H₂) := by rw [hg_eq]

omit [CompleteSpace H₂] in
/-- On `K.range`, the natural-domain pseudoinverse agrees with the inverse of
`ContinuousLinearMap.kerOrthogonalEquivRange`. -/
theorem partialPseudoInverse_apply_of_mem_range
    (K : H₁ →L[𝕜] H₂) {g : H₂} (hg : g ∈ K.range) :
    K.partialPseudoInverse ⟨g, Submodule.mem_sup_left hg⟩ =
      K.kerOrthogonalEquivRange.symm ⟨g, hg⟩ := by
  -- The range projection keeps a range vector unchanged before applying the inverse equivalence.
  simpa [ContinuousLinearMap.partialPseudoInverse] using
    congrArg K.kerOrthogonalEquivRange.symm
      (rangeProjectionOnPartialPseudoInverseDomain_apply_of_mem_range K hg)

/-- On `K.range`, the restricted natural-domain pseudoinverse is the inverse of
`ContinuousLinearMap.kerOrthogonalEquivRange`, viewed in `H₁`. -/
@[simp] theorem partialPseudoInverseOnRange_apply
    (K : H₁ →L[𝕜] H₂) (g : K.range) :
    K.partialPseudoInverseOnRange g = (K.kerOrthogonalEquivRange.symm g : H₁) := by
  change ((K.partialPseudoInverse (Submodule.inclusion le_sup_left g) : K.kerᗮ) : H₁) =
      (K.kerOrthogonalEquivRange.symm g : H₁)
  have h_apply :
      K.partialPseudoInverse (Submodule.inclusion le_sup_left g) =
        K.kerOrthogonalEquivRange.symm g := by
    change K.partialPseudoInverse ⟨(g : H₂), Submodule.mem_sup_left g.property⟩ =
        K.kerOrthogonalEquivRange.symm g
    simpa using
      partialPseudoInverse_apply_of_mem_range (K := K) (g := (g : H₂)) g.property
  exact congrArg (fun x : K.kerᗮ ↦ (x : H₁))
    h_apply

omit [CompleteSpace H₂] in
/-- On `K.rangeᗮ`, the natural-domain pseudoinverse vanishes. -/
theorem partialPseudoInverse_apply_of_mem_orthogonal
    (K : H₁ →L[𝕜] H₂) {g : H₂} (hg : g ∈ K.rangeᗮ) :
    K.partialPseudoInverse ⟨g, Submodule.mem_sup_right hg⟩ = 0 := by
  -- The orthogonal component is projected away before inverting on the range.
  simpa [ContinuousLinearMap.partialPseudoInverse] using
    congrArg K.kerOrthogonalEquivRange.symm
      (rangeProjectionOnPartialPseudoInverseDomain_apply_of_mem_orthogonal K hg)

/-- Applying `K` to the natural-domain pseudoinverse recovers every datum lying in `K.range`. -/
theorem map_partialPseudoInverse_of_mem_range
    (K : H₁ →L[𝕜] H₂) {g : H₂} (hg : g ∈ K.range) :
    K ((K.partialPseudoInverse ⟨g, Submodule.mem_sup_left hg⟩ : K.kerᗮ) : H₁) = g := by
  -- Applying `K` recovers the range component selected by the direct-sum projection.
  calc
    K ((K.partialPseudoInverse ⟨g, Submodule.mem_sup_left hg⟩ : K.kerᗮ) : H₁)
      = (K.kerOrthogonalRangeRestrict
          (K.partialPseudoInverse ⟨g, Submodule.mem_sup_left hg⟩) : H₂) := by
            symm
            exact K.kerOrthogonalRangeRestrict_apply
              (K.partialPseudoInverse ⟨g, Submodule.mem_sup_left hg⟩)
    _ = (K.rangeProjectionOnPartialPseudoInverseDomain ⟨g, Submodule.mem_sup_left hg⟩ : H₂) := by
          exact congrArg (fun y : K.range ↦ (y : H₂))
            (kerOrthogonalRangeRestrict_partialPseudoInverse K
              ⟨g, Submodule.mem_sup_left hg⟩)
    _ = g := by
          exact congrArg (fun y : K.range ↦ (y : H₂))
            (rangeProjectionOnPartialPseudoInverseDomain_apply_of_mem_range K hg)

omit [CompleteSpace H₂] in
/-- When `K.range` is complete, the natural-domain pseudoinverse coincides with the bounded
everywhere-defined pseudoinverse on `K.range ⊔ K.rangeᗮ`. -/
theorem partialPseudoInverse_eq_pseudoInverse
    (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range]
    (g : ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂)) :
    ((K.partialPseudoInverse g : K.kerᗮ) : H₁) = K.pseudoInverse g := by
  -- The bounded pseudoinverse annihilates the orthogonal remainder.
  have h := K.pseudoInverse_apply_of_mem_orthogonal
    (K.range.sub_starProjection_mem_orthogonal (g : H₂))
  rw [map_sub, sub_eq_zero] at h
  rw [h, K.pseudoInverse_apply_of_mem_range (K.range.starProjection_apply_mem (g : H₂))]
  exact congrArg (fun y : K.range ↦ ((K.kerOrthogonalEquivRange.symm y : K.kerᗮ) : H₁))
    (rangeProjectionOnPartialPseudoInverseDomain_eq_orthogonalProjectionOnto K g)

end ContinuousLinearMap
