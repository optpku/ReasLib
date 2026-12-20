/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import ReasLib.Algebra.Group.FreeGroup.CountableRank

/-!
# Subgroups of infinite rank in free groups

A free group with at least two basis generators contains a subgroup with a
countably infinite free basis. The module gives both the existence of a
subgroup with an infinite free basis and the existence of a subgroup that
requires infinitely many generators.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

universe u

public section

variable {F : Type u} [Group F] [IsFreeGroup F]

private theorem exists_countable_basis_subgroup
    (hRank : Nontrivial (IsFreeGroup.Generators F)) :
    ∃ H : Subgroup F, Nonempty (FreeGroupBasis ℕ H) := by
  obtain ⟨x, y, hxy⟩ := @exists_pair_ne _ hRank
  let f : Bool → IsFreeGroup.Generators F := fun b => if b then x else y
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp_all [f, Ne.symm hxy]
  let emb : FreeGroup ℕ →* F :=
    (IsFreeGroup.mulEquiv F).toMonoidHom.comp
      ((FreeGroup.map f).comp FreeGroup.countableRankEmbedding)
  have hemb : Function.Injective emb :=
    (IsFreeGroup.mulEquiv F).injective.comp
      ((FreeGroup.map_injective hf).comp FreeGroup.countableRankEmbedding_injective)
  exact ⟨emb.range, ⟨(FreeGroupBasis.ofFreeGroup ℕ).map (MonoidHom.ofInjective hemb)⟩⟩

private theorem freeGroup_nat_not_fg : ¬ Group.FG (FreeGroup ℕ) := by
  intro h
  have hAb : Group.FG (Abelianization (FreeGroup ℕ)) :=
    Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective _)
  letI : AddGroup.FG (FreeAbelianGroup ℕ) := AddGroup.fg_iff_mul_fg.mpr hAb
  letI : Module.Finite ℤ (FreeAbelianGroup ℕ) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact (Module.Finite.finite_basis (FreeAbelianGroup.basis ℕ)).false

/-- A free group with more than one chosen generator has a subgroup that is not finitely generated. -/
theorem exists_non_fg_subgroup_of_rank_gt_one
    (hRank : Nontrivial (IsFreeGroup.Generators F)) : ∃ H : Subgroup F, ¬ H.FG := by
  obtain ⟨H, ⟨b⟩⟩ := exists_countable_basis_subgroup hRank
  refine ⟨H, fun hH => ?_⟩
  letI : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  exact freeGroup_nat_not_fg (Group.fg_of_surjective
    (f := b.repr.toMonoidHom) b.repr.surjective)

/-- A free group with more than one chosen generator has a subgroup admitting a free basis indexed by an infinite type. -/
theorem exists_subgroup_with_infinite_free_basis_of_rank_gt_one
    (hRank : Nontrivial (IsFreeGroup.Generators F)) :
    ∃ (H : Subgroup F) (ι : Type u), Infinite ι ∧ Nonempty (FreeGroupBasis ι H) := by
  obtain ⟨H, ⟨b⟩⟩ := exists_countable_basis_subgroup hRank
  exact ⟨H, ULift.{u} ℕ, inferInstance, ⟨b.reindex Equiv.ulift.symm⟩⟩
