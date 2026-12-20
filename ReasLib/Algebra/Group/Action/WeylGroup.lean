/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Group.Action.Automorphism
public import ReasLib.Algebra.Group.Subgroup.WeylGroup
public import ReasLib.Algebra.Group.Action.QuotientStabilizer

/-!
# Weyl groups and automorphisms of transitive actions

The normalizer `N_G(H)` acts on the left coset space `G ⧸ H` by inverse right
translation. The resulting permutation homomorphism has kernel `H` and image
the group of `G`-equivariant permutations. It therefore identifies the Weyl
group `N_G(H) / H` with the `G)-set automorphism group of `G ⧸ H`.

For a point in a transitive `G)-set, the quotient by its stabilizer is
equivariantly equivalent to the original set. This identifies the Weyl group
of the stabilizer with the automorphism group of the transitive action.
-/

@[expose] public section

universe u v w

open CategoryTheory QuotientGroup Subgroup
open scoped Pointwise

variable {G : Type u} {S : Type v} [Group G] [MulAction G S]

-- Its reduction rule is needed in the exposed translation formula, while its name remains private.
set_option backward.privateInPublic true in
private noncomputable abbrev normalizerInvOpHom (H : Subgroup G) :
    normalizer (H : Set G) →* (normalizer (H : Set G)).op where
  toFun n := ⟨MulOpposite.op ((n : G)⁻¹), by
    exact (n⁻¹).2⟩
  map_one' := by
    ext
    simp
  map_mul' := by
    intro x y
    ext
    simp

-- The exposed translation formula uses a private inversion map. This scoped module-compatibility
-- option retains that formula without adding the inversion map to the public namespace.
set_option backward.privateInPublic true in
/-- Inverse right translation by the normalizer induces permutations of `G ⧸ H`. -/
noncomputable abbrev rightQuotientPermHom (H : Subgroup G) :
    normalizer (H : Set G) →* Equiv.Perm (G ⧸ H) :=
  (MulAction.toPermHom (normalizer (H : Set G)).op (G ⧸ H)).comp (normalizerInvOpHom H)

/-- The kernel of the right-translation action on `G ⧸ H` is the induced copy of `H` inside its
normalizer. -/
-- Proof sketch: a normalizer element acts trivially on `G ⧸ H` exactly when its right
-- translation fixes the identity coset, which is equivalent to lying in `H`.
theorem rightQuotientPermHom_ker_eq (H : Subgroup G) :
    (rightQuotientPermHom H).ker = H.subgroupOf (normalizer (H : Set G)) := by
  ext n
  constructor
  · intro hn
    rw [MonoidHom.mem_ker] at hn
    -- Evaluate the trivial permutation at the identity coset to read off membership in `H`.
    have hfix := congrArg (fun σ : Equiv.Perm (G ⧸ H) ↦ σ (((1 : G) : G ⧸ H))) hn
    simp [rightQuotientPermHom, normalizerInvOpHom, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hfix ⊢
    exact hfix
  · intro hn
    rw [MonoidHom.mem_ker]
    have hn' : (n : G) ∈ H := by
      simpa [Subgroup.mem_subgroupOf] using hn
    -- An element of `H` acts trivially on every left coset by right translation.
    ext q
    refine Quotient.inductionOn' q fun g ↦ ?_
    simp [rightQuotientPermHom, normalizerInvOpHom, hn']

/-- Every equivariant permutation of the coset space is inverse right translation by some
normalizer element, obtained from the image of the identity coset. -/
private theorem gset_aut_eq_rightQuotientPermHom_of_apply_one (H : Subgroup G)
    (σ : gSetAut G (G ⧸ H)) :
    ∃ n : normalizer (H : Set G), rightQuotientPermHom H n = σ.1 := by
  let q₀ : G ⧸ H := σ.1 (((1 : G) : G ⧸ H))
  let n : G := q₀.out
  have hσcomm : ∀ g : G, σ.1 ((g : G ⧸ H)) = g • q₀ := by
    intro g
    -- Equivariance lets us compute `σ` on every coset from its value at `1H`.
    simpa [q₀] using gSetAut_apply_smul (G := G) (S := G ⧸ H) σ g (((1 : G) : G ⧸ H))
  have hn_normalizer : n ∈ normalizer (H : Set G) := by
    rw [Subgroup.mem_normalizer_iff'']
    intro h
    constructor
    · intro hh
      -- If `h ∈ H`, then `h` fixes `1H`, so equivariance forces it to fix `q₀`.
      have hfix : h • q₀ = q₀ := by
        calc
          h • q₀ = σ.1 ((h : G) • (((1 : G) : G ⧸ H))) := by
            rw [gSetAut_apply_smul (G := G) (S := G ⧸ H) σ h (((1 : G) : G ⧸ H))]
          _ = σ.1 (((1 : G) : G ⧸ H)) := by simp [QuotientGroup.eq, hh]
          _ = q₀ := rfl
      have hquot : ((h * n : G) : G ⧸ H) = ((n : G) : G ⧸ H) := by
        calc
          ((h * n : G) : G ⧸ H) = h • ((n : G) : G ⧸ H) := by rfl
          _ = h • q₀ := by rw [QuotientGroup.out_eq' q₀]
          _ = q₀ := hfix
          _ = ((n : G) : G ⧸ H) := (QuotientGroup.out_eq' q₀).symm
      rw [QuotientGroup.eq] at hquot
      have hquot_inv : ((h * n)⁻¹ * n)⁻¹ ∈ H := H.inv_mem hquot
      simpa [n, mul_assoc] using hquot_inv
    · intro hh
      have hquot : ((h * n : G) : G ⧸ H) = ((n : G) : G ⧸ H) := by
        rw [QuotientGroup.eq]
        have hquot_inv : ((h * n)⁻¹ * n) ∈ H := by
          have hhinv : (n⁻¹ * h * n)⁻¹ ∈ H := H.inv_mem hh
          simpa [n, mul_assoc] using hhinv
        exact hquot_inv
      have hfix : h • q₀ = q₀ := by
        calc
          h • q₀ = h • ((n : G) : G ⧸ H) := by rw [QuotientGroup.out_eq' q₀]
          _ = ((h * n : G) : G ⧸ H) := by rfl
          _ = ((n : G) : G ⧸ H) := hquot
          _ = q₀ := QuotientGroup.out_eq' q₀
      -- Injectivity of `σ` brings the fixed-point condition back to the base coset.
      have hσeq : σ.1 ((h : G ⧸ H)) = σ.1 (((1 : G) : G ⧸ H)) := by
        calc
          σ.1 ((h : G ⧸ H)) = h • q₀ := hσcomm h
          _ = q₀ := hfix
          _ = σ.1 (((1 : G) : G ⧸ H)) := rfl
      have hbase : ((h : G) : G ⧸ H) = (((1 : G) : G) : G ⧸ H) := σ.1.injective hσeq
      simpa [QuotientGroup.eq] using hbase
  refine ⟨⟨n⁻¹, inv_mem hn_normalizer⟩, ?_⟩
  -- The chosen witness sends `1H` to `q₀`, so equivariance forces agreement on all cosets.
  ext q
  refine Quotient.inductionOn' q fun g ↦ ?_
  calc
    rightQuotientPermHom H ⟨n⁻¹, inv_mem hn_normalizer⟩ ((g : G ⧸ H)) = ((g * n : G) : G ⧸ H) := by
      simp [rightQuotientPermHom, normalizerInvOpHom]
    _ = g • q₀ := by
      rw [← QuotientGroup.out_eq' q₀]
      rfl
    _ = σ.1 ((g : G ⧸ H)) := by rw [hσcomm]

/-- Every `G`-equivariant automorphism of `G ⧸ H` comes from right translation by the normalizer. -/
-- Proof sketch: an equivariant automorphism is determined by the image of the identity coset, and
-- that image must be a coset `nH` with `n` normalizing `H`; this gives the required range
-- description.
theorem rightQuotientPermHom_range_eq (H : Subgroup G) :
    (rightQuotientPermHom H).range = gSetAut G (G ⧸ H) := by
  ext σ
  constructor
  · intro hσ
    rcases hσ with ⟨n, rfl⟩
    -- Left multiplication commutes with right multiplication on cosets.
    rw [Subgroup.mem_centralizer_iff]
    intro τ hτ
    rcases hτ with ⟨g, rfl⟩
    ext q
    refine Quotient.inductionOn' q fun x ↦ ?_
    simp [rightQuotientPermHom, normalizerInvOpHom, mul_assoc]
  · intro hσ
    -- Reconstruct the normalizer element from the image of `1H`.
    rcases gset_aut_eq_rightQuotientPermHom_of_apply_one (G := G) H ⟨σ, hσ⟩ with ⟨n, hn⟩
    exact ⟨n, hn⟩

/-- The Weyl group `N_G(H) / H` in the concrete permutation-centralizer view of
`Aut_G (G ⧸ H)`. -/
noncomputable def weylGroupMulEquivQuotientGSetAut (H : Subgroup G) :
    Subgroup.weylGroup H ≃* gSetAut G (G ⧸ H) :=
  (QuotientGroup.quotientMulEquivOfEq (rightQuotientPermHom_ker_eq H)).symm.trans
    ((QuotientGroup.quotientKerEquivRange (rightQuotientPermHom H)).trans
      (MulEquiv.subgroupCongr (rightQuotientPermHom_range_eq H)))

/-- The Weyl group `N_G(H) / H` is canonically isomorphic to `Aut_G (G ⧸ H)`. -/
noncomputable def weylGroupMulEquivQuotientAut (H : Subgroup G) :
    Subgroup.weylGroup H ≃* CategoryTheory.Aut (Action.ofMulAction G (G ⧸ H)) :=
  (weylGroupMulEquivQuotientGSetAut H).trans
    (autMulEquivGSetAut G (G ⧸ H)).symm

section QuotientStabilizer

variable {G : Type u} {S : Type v} [Group G] [MulAction G S]

/-- The inverse quotient-stabilizer equivalence sends each point to a coset mapping back to it. -/
private theorem quotientStabilizerEquivOfIsPretransitive_symm_apply
    [MulAction.IsPretransitive G S] (s : S) (x : S) :
    MulAction.ofQuotientStabilizer G s
      ((quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s).symm x) = x := by
  have hx : quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s
      ((quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s).symm x) = x :=
    (quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s).apply_symm_apply x
  rwa [quotientStabilizerEquivOfIsPretransitive_apply] at hx

/-- The inverse quotient-stabilizer equivalence is `G`-equivariant. -/
private theorem quotientStabilizerEquivOfIsPretransitive_symm_equivariant
    [MulAction.IsPretransitive G S] (s : S) (g : G) (x : S) :
    (quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s).symm (g • x) =
      g • (quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s).symm x := by
  let e := quotientStabilizerEquivOfIsPretransitive (G := G) (S := S) s
  -- Apply the forward equivariant equivalence to reduce the claim to the known equivariance law.
  apply e.injective
  calc
    e (e.symm (g • x)) = g • x := by simp [e]
    _ = MulAction.ofQuotientStabilizer G s (g • e.symm x) := by
          symm
          simpa [quotientStabilizerEquivOfIsPretransitive_apply, e] using
            quotientStabilizerEquivOfIsPretransitive_equivariant (G := G) (S := S) s g (e.symm x)
    _ = e (g • e.symm x) := by rfl

/-- Conjugation by the canonical quotient-stabilizer equivalence identifies equivariant
permutations of `G ⧸ G_s` with those of the transitive `G`-set `S`. -/
noncomputable def quotientStabilizerGSetAutMulEquiv
    [MulAction.IsPretransitive G S] (s : S) :
    gSetAut G (G ⧸ MulAction.stabilizer G s) ≃* gSetAut G S :=
  gSetAutMulEquiv (quotientStabilizerEquivOfIsPretransitive (G := G) s)
    (quotientStabilizerEquivOfIsPretransitive_equivariant s)

/-- If `G` acts transitively on `S` and `H = G_s`, then the Weyl group
`N_G(H) / H` is canonically isomorphic to the automorphism group `Aut_G S` of the `G`-set `S`. -/
noncomputable def weylGroup_stabilizer_mulEquiv_aut [MulAction.IsPretransitive G S] (s : S) :
    Subgroup.weylGroup (MulAction.stabilizer G s) ≃* CategoryTheory.Aut (Action.ofMulAction G S) :=
  (weylGroupMulEquivQuotientAut (MulAction.stabilizer G s)).trans
    ((autMulEquivGSetAut G (G ⧸ MulAction.stabilizer G s)).trans
      ((quotientStabilizerGSetAutMulEquiv s).trans (autMulEquivGSetAut G S).symm))

/-- Evaluating the Weyl-group equivalence amounts to first identify the Weyl group with
`Aut_G (G ⧸ G_s)`, pass to the concrete centralizer model, and then transport along the
quotient-stabilizer equivariant equivalence with `S`. -/
-- Proof sketch: unfold `weylGroup_stabilizer_mulEquiv_aut` and evaluate the composite
-- equivalence on the given quotient element.
theorem weylGroup_stabilizer_mulEquiv_aut_apply [MulAction.IsPretransitive G S] (s : S)
    (x : Subgroup.weylGroup (MulAction.stabilizer G s)) :
    weylGroup_stabilizer_mulEquiv_aut s x =
      (autMulEquivGSetAut G S).symm
        (quotientStabilizerGSetAutMulEquiv s
          ((autMulEquivGSetAut G (G ⧸ MulAction.stabilizer G s))
            (weylGroupMulEquivQuotientAut (MulAction.stabilizer G s) x))) := by
  -- This is exactly the value of the composite equivalence after unfolding the definition.
  rfl

end QuotientStabilizer
