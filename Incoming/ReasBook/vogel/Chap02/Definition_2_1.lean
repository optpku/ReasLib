/-
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.SingularSystem.Expansion

/-!
# The partial pseudoinverse and singular-system expansions

The partial pseudoinverse projects onto the range along its orthogonal complement, then
inverts on the kernel complement. A singular system gives series for the operator and its
partial pseudoinverse.
-/

universe u v w

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
variable [CompleteSpace H₁]

section Pseudoinverse

variable [CompleteSpace H₂]

/- vogel | Chap02.Definition_2_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Definition_2_1
Definition 2.1.2-extra-1 (1). The pseudo-inverse of `K` on its natural domain
`K.range ⊔ K.rangeᗮ`, with codomain `K.kerᗮ`. -/
#check (_root_.ContinuousLinearMap.partialPseudoInverse :
  ∀ (K : H₁ →L[𝕜] H₂), ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂) →ₗ[𝕜] K.kerᗮ)

/- The restriction of `K.partialPseudoInverse` to `K.range`, viewed as an `H₁`-valued linear
map. -/
#check (_root_.ContinuousLinearMap.partialPseudoInverseOnRange :
  ∀ (K : H₁ →L[𝕜] H₂), K.range →ₗ[𝕜] H₁)

/- On `K.range`, the restricted natural-domain pseudoinverse is the inverse of
`ContinuousLinearMap.kerOrthogonalEquivRange`, viewed in `H₁`. -/
#check (_root_.ContinuousLinearMap.partialPseudoInverseOnRange_apply :
  ∀ (K : H₁ →L[𝕜] H₂) (g : K.range),
    K.partialPseudoInverseOnRange g = (K.kerOrthogonalEquivRange.symm g : H₁))

/- Applying `K` to the natural-domain pseudoinverse recovers every datum lying in `K.range`. -/
#check (_root_.ContinuousLinearMap.map_partialPseudoInverse_of_mem_range :
  ∀ (K : H₁ →L[𝕜] H₂) {g : H₂} (hg : g ∈ K.range),
    K ((K.partialPseudoInverse ⟨g, Submodule.mem_sup_left hg⟩ : K.kerᗮ) : H₁) = g)

end Pseudoinverse

/- On `K.range`, the natural-domain pseudoinverse agrees with the inverse of
`ContinuousLinearMap.kerOrthogonalEquivRange`. -/
#check (_root_.ContinuousLinearMap.partialPseudoInverse_apply_of_mem_range :
  ∀ (K : H₁ →L[𝕜] H₂) {g : H₂} (hg : g ∈ K.range),
    K.partialPseudoInverse ⟨g, Submodule.mem_sup_left hg⟩ =
      K.kerOrthogonalEquivRange.symm ⟨g, hg⟩)

/- On `K.rangeᗮ`, the natural-domain pseudoinverse vanishes. -/
#check (_root_.ContinuousLinearMap.partialPseudoInverse_apply_of_mem_orthogonal :
  ∀ (K : H₁ →L[𝕜] H₂) {g : H₂} (hg : g ∈ K.rangeᗮ),
    K.partialPseudoInverse ⟨g, Submodule.mem_sup_right hg⟩ = 0)

/- When `K.range` is complete, the natural-domain pseudoinverse coincides with the bounded
everywhere-defined pseudoinverse on `K.range ⊔ K.rangeᗮ`. -/
#check (_root_.ContinuousLinearMap.partialPseudoInverse_eq_pseudoInverse :
  ∀ (K : H₁ →L[𝕜] H₂) [CompleteSpace K.range]
    (g : ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂)),
    ((K.partialPseudoInverse g : K.kerᗮ) : H₁) = K.pseudoInverse g)

section SingularSystem

variable [CompleteSpace H₂]
variable {K : H₁ →L[𝕜] H₂}

/- Definition 2.1.2-extra-1 (2). A singular system expands `K f` as the series
`∑ j, s_j • ⟪v_j, f⟫ • u_j`. -/
#check (_root_.ContinuousLinearMap.SingularSystem.hasSum_map :
  ∀ (S : ContinuousLinearMap.SingularSystem K) (f : H₁),
    HasSum
      (fun j : S.Index ↦
        ((S.singularValue j : 𝕜) * inner 𝕜 (S.rightBasis j : H₁) f) • (S.leftBasis j : H₂))
      (K f))

/- Definition 2.1.2-extra-1 (3). A singular system expands `K.partialPseudoInverse g` as the
series `∑ j, (⟪u_j, g⟫ / s_j) • v_j` for `g ∈ K.range ⊔ K.rangeᗮ`. -/
#check (_root_.ContinuousLinearMap.SingularSystem.hasSum_partialPseudoInverse :
  ∀ (S : ContinuousLinearMap.SingularSystem K)
    (g : ((K.range ⊔ K.rangeᗮ) : Submodule 𝕜 H₂)),
    HasSum
      (fun j : S.Index ↦
        (inner 𝕜 (S.leftBasis j : H₂) (g : H₂) / (S.singularValue j : 𝕜)) • S.rightBasis j)
      (K.partialPseudoInverse g))

end SingularSystem
