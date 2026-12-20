/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Bases of free groups

`IsFreeGroupBasis` expresses the universal property of a basis subset: every
map from the subset into a group in the same universe has a unique extension
to a homomorphism from the ambient group. A subset with this property makes
its ambient group free. Conversely, an indexed free-group basis can be
reindexed by its image, which has the subset universal property.

Any two bases of the same free group have equal cardinality. Two groups
equipped with free bases are isomorphic exactly when the bases have the same
cardinality.
-/

@[expose] public section

universe u v w

open scoped Cardinal

namespace FreeGroupBasis

/-- Any two free-group bases of the same group have index types of equal cardinality. -/
theorem cardinal_eq {F : Type u} [Group F] {ι : Type v} {κ : Type w}
    (b₁ : FreeGroupBasis ι F) (b₂ : FreeGroupBasis κ F) :
    Cardinal.lift.{w} #ι = Cardinal.lift.{v} #κ := by
  simpa using
    (Equiv.ofFreeGroupEquiv (MulEquiv.trans b₁.repr.symm b₂.repr)).lift_cardinal_eq

end FreeGroupBasis

/-- A subset of a group has the universal property of a free-group basis when every map from it to a group extends uniquely to a homomorphism from the ambient group. -/
def IsFreeGroupBasis {F : Type u} [Group F] (X : Set F) : Prop :=
  ∀ {H : Type u} [Group H] (φ : X → H), ∃! φStar : F →* H, ∀ x : X, φStar x.1 = φ x

/-- A subset with the free-basis universal property makes its ambient group free. -/
theorem IsFreeGroupBasis.isFreeGroup {F : Type u} [Group F] {X : Set F}
    (hX : IsFreeGroupBasis X) : IsFreeGroup F :=
  (FreeGroupBasis.ofUniqueLift X Subtype.val hX).isFreeGroup

namespace FreeGroupBasis

/-- Two groups carrying chosen free bases are isomorphic if and only if those bases have the same cardinality. -/
theorem nonempty_mulEquiv_iff_cardinal_eq {F₁ : Type u} {F₂ : Type u} [Group F₁] [Group F₂]
    {ι₁ : Type u} {ι₂ : Type u} (b₁ : FreeGroupBasis ι₁ F₁) (b₂ : FreeGroupBasis ι₂ F₂) :
    Nonempty (F₁ ≃* F₂) ↔ #ι₁ = #ι₂ := by
  constructor
  · rintro ⟨e⟩
    simpa using (b₁.map e).cardinal_eq b₂
  · intro hι
    obtain ⟨eι⟩ : Nonempty (ι₁ ≃ ι₂) := Cardinal.eq.mp hι
    exact ⟨(b₁.reindex eι).repr.trans b₂.repr.symm⟩

/-- If two subsets are free-group bases, their ambient groups are isomorphic exactly when the subsets have equal cardinality. -/
theorem free_group_mulEquiv_iff_basis_cardinal_eq {F₁ : Type u} {F₂ : Type u} [Group F₁]
    [Group F₂] {X₁ : Set F₁} {X₂ : Set F₂} (hX₁ : IsFreeGroupBasis X₁)
    (hX₂ : IsFreeGroupBasis X₂) :
    Nonempty (F₁ ≃* F₂) ↔ #X₁ = #X₂ := by
  let b₁ : FreeGroupBasis X₁ F₁ := FreeGroupBasis.ofUniqueLift X₁ Subtype.val hX₁
  let b₂ : FreeGroupBasis X₂ F₂ := FreeGroupBasis.ofUniqueLift X₂ Subtype.val hX₂
  simpa using FreeGroupBasis.nonempty_mulEquiv_iff_cardinal_eq b₁ b₂

end FreeGroupBasis

namespace FreeGroupBasis

/-- The range of the canonical free-group generators has the same cardinality as their index type. -/
theorem ofFreeGroup_range_cardinal_eq {X : Type u} :
    #(Set.range (FreeGroup.of : X → FreeGroup X)) = #X := by
  simpa using Cardinal.mk_range_eq (FreeGroup.of : X → FreeGroup X) FreeGroup.of_injective

/-- Reindex a free-group basis by the image subset of its indexing map. -/
protected noncomputable def reindexRange {F : Type u} [Group F] {ι : Type v}
    (b : FreeGroupBasis ι F) : FreeGroupBasis (Set.range b) F :=
  b.reindex (Equiv.ofInjective b b.injective)

/-- The range reindexing evaluates to the underlying element of the range subtype. -/
@[simp] theorem reindexRange_apply {F : Type u} [Group F] {ι : Type v}
    (b : FreeGroupBasis ι F) (x : Set.range b) : b.reindexRange x = x.1 := by
  simpa [FreeGroupBasis.reindexRange] using Equiv.apply_ofInjective_symm b.injective x

/-- A basis indexed by a subset and equal to its inclusion satisfies the subset universal property. -/
theorem isFreeGroupBasis {F : Type u} [Group F] {X : Set F} (b : FreeGroupBasis X F)
    (hb : ∀ x : X, b x = x.1) : IsFreeGroupBasis X :=
  fun {H} _ φ ↦ by
    refine ⟨b.lift φ, ?_, ?_⟩
    · intro x
      have hbx : (b.lift φ) (b x) = φ x := congr_fun (b.lift.symm_apply_apply φ) x
      simpa [hb x] using hbx
    · intro ψ hψ
      apply b.ext_hom
      intro x
      have hbx : (b.lift φ) (b x) = φ x := congr_fun (b.lift.symm_apply_apply φ) x
      calc
        ψ (b x) = ψ x.1 := by rw [hb x]
        _ = φ x := hψ x
        _ = (b.lift φ) (b x) := hbx.symm

/-- Every free-group basis induces the subset universal property on its image. -/
theorem isFreeGroupBasis_range {F : Type u} [Group F] {ι : Type v} (b : FreeGroupBasis ι F) :
    IsFreeGroupBasis (Set.range b) :=
  FreeGroupBasis.isFreeGroupBasis b.reindexRange b.reindexRange_apply

end FreeGroupBasis
