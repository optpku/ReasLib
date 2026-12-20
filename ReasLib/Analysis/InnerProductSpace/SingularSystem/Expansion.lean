/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.SingularSystem
public import ReasLib.Analysis.InnerProductSpace.Pseudoinverse

/-!
# Singular-system expansions

A singular system for a continuous linear operator between Hilbert spaces
expands its image in the left singular basis. Each coefficient is the
corresponding right-basis coefficient of the input multiplied by the singular
value. On the sum of the range and its orthogonal complement, the partial
pseudoinverse has a right-basis expansion obtained by dividing the left-basis
coefficients of the datum by the positive singular values.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
-/

public section

noncomputable section

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

variable [CompleteSpace H₁] [CompleteSpace H₂]
variable {K : H₁ →L[𝕜] H₂}

namespace SingularSystem

/-- The `u_j` coefficient of `K f` is the corresponding
singular value times the `v_j` coefficient of `f`. -/
theorem inner_leftBasis_map_eq
    (S : ContinuousLinearMap.SingularSystem K) (f : H₁) (j : S.Index) :
    inner 𝕜 (S.leftBasis j : H₂) (K f) =
      (S.singularValue j : 𝕜) * inner 𝕜 (S.rightBasis j : H₁) f := by
  -- Move `K` to the left by adjointness and then use the singular-system adjoint equation.
  rw [← ContinuousLinearMap.adjoint_inner_left K f (S.leftBasis j : H₂),
    S.adjoint_map_left j, inner_smul_left]
  simp

end SingularSystem

/-- The `u_j` coefficient of a datum in
`K.range ⊔ K.rangeᗮ` is the corresponding singular value times the `v_j` coefficient of its
natural-domain pseudoinverse. -/
private theorem inner_leftBasis_eq_singularValue_mul_inner_partialPseudoInverse
    (S : ContinuousLinearMap.SingularSystem K)
    (g : ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂)) (j : S.Index) :
    inner 𝕜 (S.leftBasis j : H₂) (g : H₂) =
      (S.singularValue j : 𝕜) *
        inner 𝕜 (S.rightBasis j : H₁) ((K.partialPseudoInverse g : K.kerᗮ) : H₁) := by
  -- Split `g` into its range and orthogonal components, then only the range part contributes.
  rcases Submodule.mem_sup.1 g.property with ⟨gr, hgr, go, hgo, hg_eq⟩
  have hsplit :
      g = ⟨gr, Submodule.mem_sup_left hgr⟩ + ⟨go, Submodule.mem_sup_right hgo⟩ := by
    ext
    simp [hg_eq]
  have hmap :
      K ((K.partialPseudoInverse g : K.kerᗮ) : H₁) = gr := by
    rw [hsplit, map_add, K.partialPseudoInverse_apply_of_mem_orthogonal hgo, add_zero]
    exact K.map_partialPseudoInverse_of_mem_range hgr
  have hgo_mem :
      go ∈ K.range.topologicalClosureᗮ := by
    simpa [Submodule.orthogonal_closure] using hgo
  have hinner_go : inner 𝕜 (S.leftBasis j : H₂) go = 0 := by
    exact Submodule.inner_right_of_mem_orthogonal (S.leftBasis j).property hgo_mem
  calc
    inner 𝕜 (S.leftBasis j : H₂) (g : H₂)
        = inner 𝕜 (S.leftBasis j : H₂) (gr + go) := by
            rw [hg_eq]
    _ = inner 𝕜 (S.leftBasis j : H₂) gr + inner 𝕜 (S.leftBasis j : H₂) go := by
          rw [inner_add_right]
    _ = inner 𝕜 (S.leftBasis j : H₂) gr := by
          rw [hinner_go, add_zero]
    _ = inner 𝕜 (S.leftBasis j : H₂) (K ((K.partialPseudoInverse g : K.kerᗮ) : H₁)) := by
          rw [← hmap]
    _ = (S.singularValue j : 𝕜) *
          inner 𝕜 (S.rightBasis j : H₁) ((K.partialPseudoInverse g : K.kerᗮ) : H₁) := by
          simpa using SingularSystem.inner_leftBasis_map_eq
            S (((K.partialPseudoInverse g : K.kerᗮ) : H₁)) j

namespace SingularSystem

/-- A singular system expands `K f` as the series
`∑ j, s_j • ⟪v_j, f⟫ • u_j`. -/
theorem hasSum_map
    (S : ContinuousLinearMap.SingularSystem K) (f : H₁) :
    HasSum
      (fun j : S.Index ↦
        (((S.singularValue j : 𝕜) * inner 𝕜 (S.rightBasis j : H₁) f) • (S.leftBasis j : H₂)))
      (K f) := by
  -- Expand `K f` in the left Hilbert basis of `K.range.topologicalClosure`.
  let hf : K.range.topologicalClosure := ⟨K f, K.range.le_topologicalClosure (K.mem_range_self f)⟩
  have hsum :
      HasSum (fun j : S.Index ↦ S.leftBasis.repr hf j • (S.leftBasis j : H₂)) (K f) := by
    simpa using (S.leftBasis.hasSum_repr hf).mapL K.range.topologicalClosure.subtypeL
  -- Rewrite the Hilbert-basis coefficients using the singular-system adjoint relation.
  refine HasSum.congr_fun hsum (fun j ↦ ?_)
  simp [hf, HilbertBasis.repr_apply_apply,
    inner_leftBasis_map_eq]

/-- A singular system expands `K.partialPseudoInverse g` as the
series `∑ j, (⟪u_j, g⟫ / s_j) • v_j` for `g ∈ K.range ⊔ K.rangeᗮ`. -/
theorem hasSum_partialPseudoInverse
    (S : ContinuousLinearMap.SingularSystem K)
    (g : ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂)) :
    HasSum
      (fun j : S.Index ↦
        ((inner 𝕜 (S.leftBasis j : H₂) (g : H₂) / (S.singularValue j : 𝕜)) • S.rightBasis j))
      (K.partialPseudoInverse g) := by
  -- Expand `K.partialPseudoInverse g` in the right Hilbert basis of `K.kerᗮ`.
  have hsum := S.rightBasis.hasSum_repr (K.partialPseudoInverse g)
  -- Rewrite the coefficients using the singular-system identity for
  -- the natural-domain pseudoinverse.
  refine HasSum.congr_fun hsum (fun j ↦ ?_)
  have hs_ne : (S.singularValue j : 𝕜) ≠ 0 := by
    exact_mod_cast (ne_of_gt (S.singularValue_pos j))
  rw [HilbertBasis.repr_apply_apply]
  apply congrArg (fun a : 𝕜 ↦ a • S.rightBasis j)
  rw [div_eq_iff hs_ne]
  simpa [mul_comm] using
    ContinuousLinearMap.inner_leftBasis_eq_singularValue_mul_inner_partialPseudoInverse
      S g j

/-- The right-basis coordinates of
`K.kerOrthogonalEquivRange.symm g` are the singular-value-rescaled left-basis coefficients of
`g`. -/
theorem rangeInverse_repr
    (S : SingularSystem K) (g : K.range) (j : S.Index) :
    S.rightBasis.repr (K.kerOrthogonalEquivRange.symm g) j =
      inner 𝕜 (S.leftBasis j : H₂) (g : H₂) / (S.singularValue j : 𝕜) := by
  have hs_ne : (S.singularValue j : 𝕜) ≠ 0 := by
    exact_mod_cast (ne_of_gt (S.singularValue_pos j))
  have hmap :
      K (((K.kerOrthogonalEquivRange.symm g : K.kerᗮ) : H₁)) = (g : H₂) := by
    -- Applying `K` to the inverse image recovers the original range datum.
    simpa only [K.kerOrthogonalRangeRestrict_apply] using
      congrArg (fun y : K.range ↦ (y : H₂)) (K.kerOrthogonalEquivRange_symm_apply g)
  have hcoeff :
      inner 𝕜 (S.leftBasis j : H₂) (g : H₂) =
        (S.singularValue j : 𝕜) *
          inner 𝕜 (S.rightBasis j : H₁) ((K.kerOrthogonalEquivRange.symm g : K.kerᗮ) : H₁) := by
    -- Rewrite the left-basis coefficient through the singular-system relation on the inverse image.
    simpa [hmap] using
      inner_leftBasis_map_eq
        S (((K.kerOrthogonalEquivRange.symm g : K.kerᗮ) : H₁)) j
  -- Solve for the right-basis coefficient by dividing through the positive singular value.
  rw [HilbertBasis.repr_apply_apply]
  apply (eq_div_iff hs_ne).2
  simpa [mul_comm] using hcoeff.symm

/-- The singular-system series for
`(K.kerOrthogonalEquivRange.symm g : H₁)` converges in `H₁`. -/
theorem hasSum_rangeInverse
    (S : SingularSystem K) (g : K.range) :
    HasSum
      (fun j : S.Index ↦
        ((inner 𝕜 (S.leftBasis j : H₂) (g : H₂) / (S.singularValue j : 𝕜)) •
          (S.rightBasis j : H₁)))
      (K.kerOrthogonalEquivRange.symm g : H₁) := by
  rcases g with ⟨g, hg⟩
  have hsum := S.hasSum_partialPseudoInverse (⟨g, Submodule.mem_sup_left hg⟩ :
    (K.range ⊔ K.rangeᗮ : Submodule 𝕜 H₂))
  rw [K.partialPseudoInverse_apply_of_mem_range hg] at hsum
  simpa using hsum.mapL K.kerᗮ.subtypeL

end SingularSystem

end ContinuousLinearMap
