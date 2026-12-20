/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.Algebra.Order.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice

import ReasLib.GroupTheory.FreeGroup.SchreierRank

/-!
# Takahasi's theorem on ascending chains in free groups

An ascending sequence of finitely generated subgroups of a free group
with uniformly bounded ranks eventually stabilizes. Its union then
equals one of the stages. If a free basis of the union were infinite,
one could choose more basis elements than the rank bound and find
them all in a single stage. Projecting onto those generators would
give a quotient of that stage with rank exceeding the bound.
-/

universe u

public section

namespace Subgroup

variable {F : Type u} [Group F] [IsFreeGroup F]
variable (H : ℕ →o Subgroup F)

/-- In an ambient free group, an ascending chain of finitely generated subgroups
whose ranks are uniformly bounded is eventually constant. -/
theorem exists_stabilizing_index_of_bounded_rank (r : ℕ)
    (hfg : ∀ n, (H n).FG)
    (hrank :
      ∀ n,
        -- Local instance justification (proof-local temporary data): Group.rank requires the canonical finite-generation instance for this stage.
        letI : Group.FG (H n) :=
          (Group.fg_iff_subgroup_fg (H n)).2 (hfg n)
        Group.rank (H n) ≤ r) :
    ∃ N, ∀ n, N ≤ n → H n = H N := by
  classical
  let K := ⨆ n, H n
  let b := IsFreeGroup.basis K
  have stage {x : F} (hx : x ∈ K) : ∃ n, x ∈ H n :=
    (mem_iSup_of_directed H.monotone.directed_le).mp hx
  have finiteStage (S : Finset K) : ∃ N, ∀ x ∈ S, (x : F) ∈ H N := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert x S hx ih =>
      obtain ⟨n, hn⟩ := stage x.property
      obtain ⟨m, hm⟩ := ih
      refine ⟨max n m, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact H.monotone (le_max_left _ _) hn
      · exact H.monotone (le_max_right _ _) (hm y hy)
  haveI : Finite (IsFreeGroup.Generators K) := by
    apply not_infinite_iff_finite.mp
    intro h
    let e : Fin (r + 1) ↪ IsFreeGroup.Generators K :=
      Fin.valEmbedding.trans (Infinite.natEmbedding _)
    obtain ⟨N, hN⟩ := finiteStage (Finset.univ.image fun i ↦ b (e i))
    let p : K →* FreeGroup (Fin (r + 1)) :=
      b.lift (fun j ↦ FreeGroup.of (Function.invFun e j))
    let q := p.comp (Subgroup.inclusion (le_iSup H N))
    have hq : Function.Surjective q := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨b (e i), hN _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩, ?_⟩
      change p (b (e i)) = FreeGroup.of i
      have he := congr_fun (b.lift.symm_apply_apply
        (fun j ↦ FreeGroup.of (Function.invFun e j))) (e i)
      change p (b (e i)) = _ at he
      simpa only [Function.leftInverse_invFun e.injective i] using he
    letI : Group.FG (H N) := (Group.fg_iff_subgroup_fg (H N)).2 (hfg N)
    letI : Group.FG (FreeGroup (Fin (r + 1))) := Group.fg_of_surjective hq
    obtain ⟨_, hcard⟩ := (FreeGroupBasis.ofFreeGroup (Fin (r + 1))).exists_fintype_card_eq_rank
    rw [← Nat.card_eq_fintype_card, Nat.card_fin] at hcard
    exact (Nat.not_succ_le_self r) (hcard.trans_le ((Group.rank_le_of_surjective q hq).trans (hrank N)))
  letI := Fintype.ofFinite (IsFreeGroup.Generators K)
  obtain ⟨N, hN⟩ := finiteStage (Finset.univ.image b)
  have hKN : K ≤ H N := by
    have htop : Subgroup.closure (Set.range b) = ⊤ := by
      rw [← FreeGroup.range_lift_eq_closure]
      have he : FreeGroup.lift b = b.repr.symm.toMonoidHom := by
        apply FreeGroup.ext_hom
        intro i
        exact FreeGroup.lift_apply_of
      rw [he]
      exact MonoidHom.range_eq_top.mpr b.repr.symm.surjective
    have hgen : Subgroup.closure (Set.range b) ≤ (H N).comap K.subtype :=
      (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hN _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    rw [htop] at hgen
    exact fun x hx ↦ hgen (show (⟨x, hx⟩ : K) ∈ (⊤ : Subgroup K) from trivial)
  exact ⟨N, fun n hn ↦ le_antisymm ((le_iSup H n).trans hKN) (H.monotone hn)⟩

/-- If such a bounded-rank ascending chain stabilizes, its supremum equals a
stabilized stage. -/
theorem exists_iSup_eq_of_bounded_rank (r : ℕ)
    (hfg : ∀ n, (H n).FG)
    (hrank :
      ∀ n,
        -- Local instance justification (proof-local temporary data): Group.rank requires the canonical finite-generation instance for this stage.
        letI : Group.FG (H n) :=
          (Group.fg_iff_subgroup_fg (H n)).2 (hfg n)
        Group.rank (H n) ≤ r) :
    ∃ N, (⨆ n, H n) = H N := by
  have hstab : ∃ N, ∀ n, N ≤ n → H n = H N :=
    exists_stabilizing_index_of_bounded_rank H r hfg hrank
  rcases hstab with ⟨N, hN⟩
  refine ⟨N, le_antisymm ?_ (le_iSup H N)⟩
  refine iSup_le fun n ↦ ?_
  by_cases hn : n ≤ N
  · exact H.monotone hn
  · exact (hN n (Nat.le_of_not_ge hn)).le

end Subgroup

end
