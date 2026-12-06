/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.Pseudoinverse.Bounded

/-!
# Pseudoinverse and minimum-norm solutions

The restriction to the orthogonal complement of the kernel identifies it with the range.
For a closed range between Hilbert spaces, the bounded pseudoinverse returns a
least-squares minimum-norm solution for every datum.
-/

universe u v w

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/- The range-valued restriction applies `K` on its kernel complement and has trivial kernel. -/
#check (_root_.ContinuousLinearMap.kerOrthogonalRangeRestrict :
  (K : H₁ →L[𝕜] H₂) → K.kerᗮ →L[𝕜] K.range)
#check (_root_.ContinuousLinearMap.kerOrthogonalRangeRestrict_apply :
  ∀ (K : H₁ →L[𝕜] H₂) (x : K.kerᗮ), (K.kerOrthogonalRangeRestrict x : H₂) = K x)
#check (_root_.ContinuousLinearMap.kerOrthogonalRangeRestrict_ker_eq_bot :
  ∀ (K : H₁ →L[𝕜] H₂), K.kerOrthogonalRangeRestrict.ker = ⊥)

section

variable [CompleteSpace H₁]

/- Completeness of the domain gives surjectivity and a linear equivalence.
Completeness of the range gives a continuous linear equivalence. -/
#check (_root_.ContinuousLinearMap.kerOrthogonalRangeRestrict_range_eq_top :
  ∀ (K : H₁ →L[𝕜] H₂), K.kerOrthogonalRangeRestrict.range = ⊤)
#check (_root_.ContinuousLinearMap.kerOrthogonalRangeRestrict_bijective :
  ∀ (K : H₁ →L[𝕜] H₂), Function.Bijective K.kerOrthogonalRangeRestrict)
#check (_root_.ContinuousLinearMap.kerOrthogonalRangeContinuousEquiv :
  ∀ (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range], K.kerᗮ ≃L[𝕜] K.range)
#check (_root_.ContinuousLinearMap.kerOrthogonalEquivRange :
  (K : H₁ →L[𝕜] H₂) → K.kerᗮ ≃ₗ[𝕜] K.range)
#check (_root_.ContinuousLinearMap.kerOrthogonalEquivRange_apply :
  ∀ (K : H₁ →L[𝕜] H₂) (x : K.kerᗮ),
    K.kerOrthogonalEquivRange x = K.kerOrthogonalRangeRestrict x)
#check (_root_.ContinuousLinearMap.kerOrthogonalEquivRange_symm_apply :
  ∀ (K : H₁ →L[𝕜] H₂) (y : K.range),
    K.kerOrthogonalRangeRestrict (K.kerOrthogonalEquivRange.symm y) = y)

/- The complete-range pseudoinverse applies the inverse equivalence to the orthogonal projection.
It gives the inverse image in the kernel complement on the range and vanishes on the range's
orthogonal complement. -/
#check (_root_.ContinuousLinearMap.pseudoInverse :
  ∀ (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range], H₂ →L[𝕜] H₁)
#check (_root_.ContinuousLinearMap.pseudoInverse_apply :
  ∀ (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] (g : H₂),
    K.pseudoInverse g =
      (K.kerOrthogonalRangeContinuousEquiv.symm (K.range.orthogonalProjectionOnto g) : H₁))
#check (_root_.ContinuousLinearMap.pseudoInverse_apply_of_mem_range :
  ∀ (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] {g : H₂} (hg : g ∈ K.range),
    K.pseudoInverse g = (K.kerOrthogonalEquivRange.symm ⟨g, hg⟩ : H₁))
#check (_root_.ContinuousLinearMap.pseudoInverse_apply_of_mem_orthogonal :
  ∀ (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] {g : H₂}, g ∈ K.rangeᗮ → K.pseudoInverse g = 0)
#check (_root_.ContinuousLinearMap.isLeastSquaresMinimumNormSolution_pseudoInverse :
  ∀ (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range] (g : H₂),
    K.IsLeastSquaresMinimumNormSolution g (K.pseudoInverse g))

end

section

variable [CompleteSpace H₂] (K : H₁ →L[𝕜] H₂)

/- A closed range in a complete codomain is a Banach space. Closedness can be supplied
explicitly or inferred as an instance. -/
#check (@_root_.IsClosed.completeSpace_coe H₂ _ _ (Set.range K) :
  IsClosed (Set.range K) → CompleteSpace K.range)
#check (@_root_.IsClosed.completeSpace_coe H₂ _ _ (Set.range K) :
  ∀ [IsClosed (Set.range K)], CompleteSpace K.range)

end

variable [CompleteSpace H₁] [CompleteSpace H₂]

#check (_root_.ContinuousLinearMap.pseudoInverseOfClosedRange :
  (K : H₁ →L[𝕜] H₂) → IsClosed (Set.range K) → H₂ →L[𝕜] H₁)
#check (_root_.ContinuousLinearMap.pseudoInverseOfClosedRange_apply_of_mem_range :
  ∀ (K : H₁ →L[𝕜] H₂) (hclosed : IsClosed (Set.range K)) {g : H₂} (hg : g ∈ K.range),
    K.pseudoInverseOfClosedRange hclosed g = (K.kerOrthogonalEquivRange.symm ⟨g, hg⟩ : H₁))

/- vogel | Chap02.Theorem_2_17 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Theorem_2_17.Pseudoinverse
With closed range, the bounded pseudoinverse selects a least-squares
minimum-norm solution for every datum.
-/
#check (_root_.ContinuousLinearMap.isLeastSquaresMinimumNormSolution_pseudoInverseOfClosedRange :
  ∀ (K : H₁ →L[𝕜] H₂) (hclosed : IsClosed (Set.range K)) (g : H₂),
    K.IsLeastSquaresMinimumNormSolution g (K.pseudoInverseOfClosedRange hclosed g))
