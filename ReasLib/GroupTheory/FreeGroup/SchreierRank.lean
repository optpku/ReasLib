/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

import ReasLib.GroupTheory.FreeGroup.SchreierRank.IndexFormula
import Mathlib.LinearAlgebra.FreeModule.Int
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The Schreier rank formula

For a finite-index subgroup `H` of a finite-rank free group `F`, the
Schreier formula gives `Group.rank H - 1 = H.index * (Group.rank F - 1)`.
The module also shows that the cardinality of any free basis of a finitely
generated group equals its intrinsic group rank.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

universe u

public section

variable {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]

/-- A free basis of a finitely generated group has cardinality equal to the group rank. -/
theorem FreeGroupBasis.exists_fintype_card_eq_rank {G : Type*} [Group G] [Group.FG G]
    {α : Type*} (b : FreeGroupBasis α G) :
    ∃ (_ : Fintype α), Fintype.card α = Group.rank G := by
  classical
  let ab : FreeGroup α →* Multiplicative (FreeAbelianGroup α) := Abelianization.of
  let project := ab.comp b.repr.toMonoidHom
  have hp : Function.Surjective project :=
    (QuotientGroup.mk'_surjective _ : Function.Surjective ab).comp b.repr.surjective
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec G
  let t := (s.image project).image Multiplicative.toAdd
  have ht : Submodule.span ℤ (t : Set (FreeAbelianGroup α)) = ⊤ := by
    have ht' : Subgroup.closure (↑(s.image project) : Set (Multiplicative (FreeAbelianGroup α))) = ⊤ := by
      rw [Finset.coe_image, ← MonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective _ hp]
    rw [← AddSubgroup.toIntSubmodule_closure]
    have hsets : (Additive.toMul ⁻¹' (↑(s.image project) :
        Set (Multiplicative (FreeAbelianGroup α)))) = (t : Set (FreeAbelianGroup α)) := by
      ext x
      change Multiplicative.ofAdd x ∈ s.image project ↔ x ∈ t
      constructor
      · intro hx
        exact Finset.mem_image.mpr
          ⟨Multiplicative.ofAdd x, hx, rfl⟩
      · intro hx
        obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
        have he' : a = Multiplicative.ofAdd x := congrArg Multiplicative.ofAdd he
        exact he' ▸ ha
    have hh := congrArg (Subgroup.toAddSubgroup (G := Multiplicative (FreeAbelianGroup α))) ht'
    rw [Subgroup.toAddSubgroup_closure, OrderIso.map_top, hsets] at hh
    change AddSubgroup.closure (t : Set (FreeAbelianGroup α)) = ⊤ at hh
    rw [hh]
    rfl
  have hlo := linearIndependent_le_span_finset _ (FreeAbelianGroup.basis α).linearIndependent t ht
  haveI : Finite α := Cardinal.lt_aleph0_iff_finite.mp (hlo.trans_lt Cardinal.natCast_lt_aleph0)
  letI := Fintype.ofFinite α
  refine ⟨inferInstance, le_antisymm ?_ ?_⟩
  · have hcard : Fintype.card α ≤ t.card := by
      rw [Cardinal.mk_fintype] at hlo
      exact_mod_cast hlo
    exact hcard.trans (Finset.card_image_le.trans (Finset.card_image_le.trans_eq hs))
  · let s' := Finset.univ.image b
    have hr : Subgroup.closure (s' : Set G) = ⊤ := by
      rw [show (s' : Set G) = Set.range b by simp [s']]
      change Subgroup.closure (Set.range (b.repr.symm ∘ FreeGroup.of)) = ⊤
      rw [Set.range_comp]
      change Subgroup.closure (b.repr.symm.toMonoidHom '' Set.range FreeGroup.of) = ⊤
      rw [← MonoidHom.map_closure b.repr.symm.toMonoidHom,
        FreeGroup.closure_range_of, Subgroup.map_top_of_surjective _ b.repr.symm.surjective]
    exact (Group.rank_le hr).trans (by simp [s', Finset.card_image_of_injective _ b.injective])

/-- A finite-index subgroup of a finite-rank free group has rank one less than
its index times the ambient group's rank one less. -/
theorem finiteIndex_subgroup_rank_sub_one_eq (H : Subgroup F) [H.FiniteIndex] :
    Group.rank H - 1 = H.index * (Group.rank F - 1) := by
  classical
  let b := IsFreeGroup.basis F
  obtain ⟨hfinite, hrank⟩ := b.exists_fintype_card_eq_rank
  let H' := H.map b.repr.toMonoidHom
  have hindex : H'.index = H.index := Subgroup.index_map_equiv H b.repr
  haveI : H'.FiniteIndex := Subgroup.finiteIndex_iff.mpr
    (hindex ▸ (Subgroup.finiteIndex_iff.mp (inferInstance : H.FiniteIndex)))
  rcases isEmpty_or_nonempty (IsFreeGroup.Generators F) with hempty | hnonempty
  · haveI : Subsingleton F := b.repr.injective.subsingleton
    simp [Group.rank_eq_zero]
  · obtain ⟨bh⟩ := GraphCoveringTheory.schreier_basis_fintype_proved _ H'
    obtain ⟨_, hcard⟩ := (bh.map (b.repr.subgroupMap H).symm).exists_fintype_card_eq_rank
    rw [← Nat.card_eq_fintype_card, Nat.card_fin, hindex, hrank] at hcard
    omega

end
