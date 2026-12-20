/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import ReasLib.GroupTheory.SQUniversal
import ReasLib.Algebra.Group.FreeGroup.CountableRank
import Mathlib.Algebra.Group.ULift
import Mathlib.GroupTheory.CoprodI
import ReasLib.GroupTheory.Coprod.FactorCommutators

/-!
# SQ-universality of free products

The free product of two nontrivial groups is SQ-universal when at least one
factor has order different from two. In the formulation here, every countable
group embeds in a quotient of a subgroup of the free product.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 5.
-/

public section

universe u v w

open scoped Monoid.Coprod commutatorElement

namespace Monoid.Coprod

private abbrev LiftedFactors (X : Type u) (Y : Type v) : Bool → Type (max u v)
  | false => ULift.{v} X
  | true => ULift.{u} Y

private theorem commutator_injective_left {X : Type u} {Y : Type v} [Group X] [Group Y]
    {a a' : X} {b : Y} (ha : a ≠ 1) (ha' : a' ≠ 1) (hb : b ≠ 1)
    (h : ⁅(inl a : X ∗ Y), (inr b : X ∗ Y)⁆ =
      ⁅(inl a' : X ∗ Y), (inr b : X ∗ Y)⁆) : a = a' := by
  classical
  let M := LiftedFactors X Y
  -- The indexed coproduct needs one group structure for each lifted factor.
  let _ (i : Bool) : Group (M i) := by
    cases i
    · exact ULift.group
    · exact ULift.group
  let left : X →* CoprodI M :=
    (CoprodI.of (i := false)).comp MulEquiv.ulift.symm.toMonoidHom
  let right : Y →* CoprodI M :=
    (CoprodI.of (i := true)).comp MulEquiv.ulift.symm.toMonoidHom
  let word (x : X) (hx : x ≠ 1) : CoprodI.Word M :=
    .cons (i := false) (ULift.up x)
      (.cons (i := true) (ULift.up b)
        (.cons (i := false) (ULift.up x⁻¹)
          (.cons (i := true) (ULift.up b⁻¹) .empty (by simp [CoprodI.Word.fstIdx])
            (fun e ↦ hb (inv_eq_one.mp (congrArg ULift.down e))))
          (by simp) (fun e ↦ hx (inv_eq_one.mp (congrArg ULift.down e))))
        (by simp) (fun e ↦ hb (congrArg ULift.down e)))
      (by simp) (fun e ↦ hx (congrArg ULift.down e))
  have prod_word (x : X) (hx : x ≠ 1) :
      (word x hx).prod = lift left right ⁅(inl x : X ∗ Y), (inr b : X ∗ Y)⁆ := by
    simp only [word, CoprodI.Word.prod_cons, CoprodI.Word.prod_empty, mul_one,
      commutatorElement_def, ← map_inv (inl : X →* X ∗ Y), ← map_inv (inr : Y →* X ∗ Y),
      map_mul, lift_apply_inl, lift_apply_inr, mul_assoc]
    rfl
  have hw : word a ha = word a' ha' :=
    (CoprodI.Word.equiv (M := M)).symm.injective <| by
      change (word a ha).prod = (word a' ha').prod
      rw [prod_word, prod_word, h]
  have hhead := congrArg (fun w : CoprodI.Word M ↦ w.toList.head?) hw
  change some (Sigma.mk false (ULift.up a) : Sigma M) =
    some (Sigma.mk false (ULift.up a')) at hhead
  have hletters : (ULift.up a : M false) = ULift.up a' :=
    eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hhead)).2
  exact congrArg (fun x : M false ↦ x.down) hletters

private theorem isSQUniversal_of_left_card_ne_two
    {X : Type u} {Y : Type v} [Group X] [Nontrivial X] [Group Y] [Nontrivial Y]
    (hX : Nat.card X ≠ 2) : IsSQUniversal.{max u v, w} (X ∗ Y) := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (1 : X)
  obtain ⟨a', ha', haa'⟩ : ∃ a' : X, a' ≠ 1 ∧ a' ≠ a := by
    by_contra! h
    exact hX ((Nat.card_eq_two_iff' (1 : X)).2 ⟨a, ha, h⟩)
  obtain ⟨b, hb⟩ := exists_ne (1 : Y)
  let c (x : X) (hx : x ≠ 1) : factorCommutators X Y :=
    ⟨⁅inl x, inr b⁆, (mem_factorCommutators_iff X Y _).2 ⟨x, hx, b, hb, rfl⟩⟩
  have hne : c a ha ≠ c a' ha' := fun h ↦
    haa' (commutator_injective_left ha ha' hb (congrArg Subtype.val h)).symm
  let select : Bool → factorCommutators X Y := fun b ↦ if b then c a' ha' else c a ha
  have hselect : Function.Injective select := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  have hlift : Function.Injective (FreeGroup.lift (Subtype.val : factorCommutators X Y → X ∗ Y)) := by
    rw [← closure_preimage_isFreeGroupBasis_iff_injective_lift, closure_factorCommutators]
    exact factorCommutators_isFreeGroupBasis X Y
  apply IsSQUniversal.of_freeGroup_nat_embedding
    ((FreeGroup.lift Subtype.val).comp
      ((FreeGroup.map select).comp FreeGroup.countableRankEmbedding))
  exact hlift.comp ((FreeGroup.map_injective hselect).comp FreeGroup.countableRankEmbedding_injective)

/-- If two nontrivial groups do not both have order two, every countable group embeds in
a quotient of a subgroup of their free product. Thus their free product is `SQ`-universal. -/
theorem isSQUniversal {X : Type u} {Y : Type v} [Group X] [Nontrivial X] [Group Y] [Nontrivial Y]
    (h : ¬ (Nat.card X = 2 ∧ Nat.card Y = 2)) : IsSQUniversal.{max u v, w} (X ∗ Y) := by
  by_cases hX : Nat.card X = 2
  · exact IsSQUniversal.of_mulEquiv (MulEquiv.coprodComm Y X)
      (isSQUniversal_of_left_card_ne_two fun hY ↦ h ⟨hX, hY⟩)
  · exact isSQUniversal_of_left_card_ne_two hX

end Monoid.Coprod
