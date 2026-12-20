/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Automorphisms of group actions

For a group `G` acting on a set `S`, `gSetAut G S` is the subgroup of
permutations of `S` that commute with every action permutation. Membership in
this centralizer is equivalent to `G`-equivariance, and
`autMulEquivGSetAut` identifies it with the automorphism group of the action
as an object in the category of `G`-sets.

An equivariant bijection between two `G`-sets induces a group isomorphism
between their permutation centralizers by conjugation.
-/

@[expose] public section

universe u v w

open CategoryTheory Subgroup

variable {G : Type u} {S : Type v} [Group G] [MulAction G S]

/-- The concrete centralizer view of `Aut_G S` inside `Equiv.Perm S`. -/
abbrev gSetAut (G : Type u) (S : Type v) [Group G] [MulAction G S] : Subgroup (Equiv.Perm S) :=
  centralizer ((MulAction.toPermHom G S).range : Set (Equiv.Perm S))

-- The private conversion definitions must be available to the exposed equivalence below;
-- these scoped options export their reduction rules while retaining their private names.
set_option backward.privateInPublic true in
private noncomputable def autToPerm (f : CategoryTheory.Aut (Action.ofMulAction G S)) : Equiv.Perm S where
  toFun := f.asIso.hom.hom
  invFun := f.asIso.inv.hom
  left_inv x := by
    change (f.asIso.hom.hom ≫ f.asIso.inv.hom) x = x
    rw [Action.hom_inv_hom]
    rfl
  right_inv x := by
    change (f.asIso.inv.hom ≫ f.asIso.hom.hom) x = x
    rw [Action.inv_hom_hom]
    rfl

set_option backward.privateInPublic true in
private noncomputable def autToGSetAut (f : CategoryTheory.Aut (Action.ofMulAction G S)) : gSetAut G S :=
  ⟨autToPerm f, by
    intro τ hτ
    rcases hτ with ⟨g, rfl⟩
    ext x
    exact (congrArg (fun k : S ⟶ S ↦ k x) (f.asIso.hom.comm g)).symm⟩

set_option backward.privateInPublic true in
private noncomputable def gSetAutToAut (σ : gSetAut G S) : CategoryTheory.Aut (Action.ofMulAction G S) :=
  Aut.of <| Action.mkIso σ.1.toIso fun g ↦ by
    ext x
    have hσ : (MulAction.toPermHom G S) g * σ.1 = σ.1 * (MulAction.toPermHom G S) g :=
      (show σ.1 ∈ centralizer ((MulAction.toPermHom G S).range : Set (Equiv.Perm S)) from σ.2)
        _ ⟨g, rfl⟩
    exact (congrArg (fun τ : Equiv.Perm S ↦ τ x) hσ).symm

-- The exposed computation equations use private conversion maps. This scoped module-compatibility
-- option preserves both their private names and the reduction behavior of the equivalence.
set_option backward.privateInPublic true in
/-- The intrinsic automorphism group `Aut_G S` is canonically equivalent to its concrete
centralizer view in `Equiv.Perm S`. -/
noncomputable def autMulEquivGSetAut (G : Type u) (S : Type v) [Group G] [MulAction G S] :
    CategoryTheory.Aut (Action.ofMulAction G S) ≃* gSetAut G S where
  toFun := autToGSetAut
  invFun := gSetAutToAut
  left_inv f := by
    ext x <;> rfl
  right_inv σ := by
    ext x <;> rfl
  map_mul' f g := by
    ext x <;> rfl

/-- A permutation centralizing the action is `G`-equivariant. -/
theorem gSetAut_apply_smul (σ : gSetAut G S) (g : G) (x : S) :
    σ.1 (g • x) = g • σ.1 x := by
  -- Centralizing the image of `toPermHom` is exactly equivariance.
  have hcomm : (MulAction.toPermHom G S) g * σ.1 = σ.1 * (MulAction.toPermHom G S) g :=
    (Subgroup.mem_centralizer_iff.mp σ.2) _ ⟨g, rfl⟩
  have happly := congrArg (fun τ : Equiv.Perm S ↦ τ x) hcomm
  simpa using happly.symm

/-- A permutation belongs to the centralizer of the action precisely when it is equivariant. -/
theorem mem_gSetAut_iff (σ : Equiv.Perm S) :
    σ ∈ gSetAut G S ↔ ∀ (g : G) (x : S), σ (g • x) = g • σ x := by
  constructor
  · intro h
    exact gSetAut_apply_smul ⟨σ, h⟩
  · intro h
    intro τ hτ
    rcases hτ with ⟨g, rfl⟩
    ext x
    exact (h g x).symm

private theorem equiv_symm_apply_smul {T : Type w} [MulAction G T]
    (e : S ≃ T) (he : ∀ (g : G) (x : S), e (g • x) = g • e x) (g : G) (x : T) :
    e.symm (g • x) = g • e.symm x := by
  apply e.injective
  simpa using (he g (e.symm x)).symm

/-- Conjugation by a `G`-equivariant equivalence identifies the permutation centralizers
of the two actions. Only forward equivariance is required. -/
noncomputable def gSetAutMulEquiv {T : Type w} [MulAction G T]
    (e : S ≃ T) (he : ∀ (g : G) (x : S), e (g • x) = g • e x) :
    gSetAut G S ≃* gSetAut G T where
  toFun σ := ⟨e.permCongrHom σ.1, by
    rw [mem_gSetAut_iff]
    intro g x
    change e (σ.1 (e.symm (g • x))) = g • e (σ.1 (e.symm x))
    rw [equiv_symm_apply_smul e he, gSetAut_apply_smul, he]⟩
  invFun τ := ⟨e.permCongrHom.symm τ.1, by
    rw [mem_gSetAut_iff]
    intro g x
    change e.symm (τ.1 (e (g • x))) = g • e.symm (τ.1 (e x))
    rw [he, gSetAut_apply_smul, equiv_symm_apply_smul e he]⟩
  left_inv σ := by
    apply Subtype.ext
    exact e.permCongrHom.symm_apply_apply σ.1
  right_inv τ := by
    apply Subtype.ext
    exact e.permCongrHom.apply_symm_apply τ.1
  map_mul' σ τ := by
    apply Subtype.ext
    exact e.permCongrHom.map_mul σ.1 τ.1

/-- Equivariant conjugation acts on a permutation by `x ↦ e (σ (e.symm x))`. -/
theorem gSetAutMulEquiv_apply {T : Type w} [MulAction G T]
    (e : S ≃ T) (he : ∀ (g : G) (x : S), e (g • x) = g • e x)
    (σ : gSetAut G S) (x : T) :
    (gSetAutMulEquiv e he σ).1 x = e (σ.1 (e.symm x)) := rfl

