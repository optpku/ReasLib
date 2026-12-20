/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.GroupTheory.BlockingPair
public import ReasLib.GroupTheory.PushoutI.TwoFactor
public import ReasLib.GroupTheory.SQUniversal
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import ReasLib.Algebra.Group.FreeGroup.CountableRank
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# SQ-universality of amalgamated free products

A group is SQ-universal if every countable group embeds in one of its
quotients. For an amalgamated free product, two distinct nontrivial
left cosets of the amalgamated subgroup in one factor and an element
outside the amalgamated subgroup in the other yield a free subgroup of
countable rank. The resulting criterion applies when the first
amalgamated subgroup admits a blocking pair and the second is proper.
It also applies in the stated case of a finitely generated infinite-index
subgroup of a free group amalgamated with a proper subgroup.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 5.
-/

public section

universe u v w

set_option autoImplicit false

open Monoid.CoprodI

namespace Subgroup.amalgamatedProductAlong

variable {H : Type u} {K : Type v} [Group H] [Group K]
variable {A : Subgroup H} {B : Subgroup K} (e : A ≃* B)

private abbrev maps :=
  twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom)

private def HasOutsideWord (head : Option Bool) (z : Subgroup.amalgamatedProductAlong e) :
    Prop :=
  ∃ word : Word (twoFactorFamily H K),
    word.fstIdx = head ∧ Monoid.PushoutI.Reduced (maps e) word ∧ ofWord e word = z

private theorem emptyOutsideWord : HasOutsideWord e none 1 := by
  refine ⟨Word.empty, rfl, ?_, ?_⟩
  · intro a ha
    simp [Word.empty] at ha
  · change Monoid.PushoutI.ofCoprodI (Word.empty : Word (twoFactorFamily H K)).prod = 1
    rw [Word.prod_empty, map_one]

private theorem prependOutside {head : Option Bool} {z : Subgroup.amalgamatedProductAlong e}
    (hw : HasOutsideWord e head z) {i : Bool} (hi : head ≠ some i)
    (a : twoFactorFamily H K i) (ha : a ∉ (maps e i).range) :
    HasOutsideWord e (some i) (Monoid.PushoutI.of i a * z) := by
  obtain ⟨word, hhead, hred, hval⟩ := hw
  have hidx : word.fstIdx ≠ some i := hhead ▸ hi
  have hne : a ≠ 1 := fun h ↦ ha ⟨1, by rw [map_one, h]⟩
  refine ⟨Word.cons a word hidx hne, Word.fstIdx_cons .., ?_, ?_⟩
  · intro g hg
    change g ∈ ⟨i, a⟩ :: word.toList at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ha
    · exact hred _ hg
  · change Monoid.PushoutI.ofCoprodI (Word.cons a word hidx hne).prod =
      Monoid.PushoutI.of i a * z
    rw [Word.prod_cons, map_mul, Monoid.PushoutI.ofCoprodI_of]
    exact congrArg (Monoid.PushoutI.of i a * ·) hval

private theorem prependLeft {head : Option Bool} {z : Subgroup.amalgamatedProductAlong e}
    (hw : HasOutsideWord e head z) (hi : head ≠ some false)
    {a : H} (ha : a ∉ A) : HasOutsideWord e (some false) (left e a * z) := by
  refine prependOutside e hw hi (ULift.up a) ?_
  rintro ⟨p, hp⟩
  have hpa : (p : H) = a := congrArg ULift.down hp
  exact ha (hpa ▸ p.property)

private theorem prependRight {head : Option Bool} {z : Subgroup.amalgamatedProductAlong e}
    (hw : HasOutsideWord e head z) (hi : head ≠ some true)
    {b : K} (hb : b ∉ B) : HasOutsideWord e (some true) (right e b * z) := by
  refine prependOutside e hw hi (ULift.up b) ?_
  rintro ⟨p, hp⟩
  have hpb : (e p : K) = b := congrArg ULift.down hp
  exact hb (hpb ▸ (e p).property)

private theorem outsideWord_ne_one {i : Bool} {z : Subgroup.amalgamatedProductAlong e}
    (hw : HasOutsideWord e (some i) z) : z ≠ 1 := by
  obtain ⟨word, hhead, hred, rfl⟩ := hw
  have hlen : 1 ≤ word.toList.length := by
    cases h : word.toList with
    | nil => simp [Word.fstIdx, h] at hhead
    | cons => simp
  exact Monoid.PushoutI.twoFactorReduced_prod_ne_one A.subtype
    (B.subtype.comp e.toMonoidHom) Subtype.coe_injective
    (Subtype.coe_injective.comp e.injective) (Or.inr hred) hlen

private theorem lift_alternating_injective (t : Bool → H) (b : K)
    (ht : ∀ i, t i ∉ A) (hsep : ∀ i j, i ≠ j → (t i)⁻¹ * t j ∉ A) (hb : b ∉ B) :
    Function.Injective (FreeGroup.lift fun i ↦
      left e (t i) * right e b * (left e (t i))⁻¹ * right e b) := by
  let L := left e
  let R := right e
  let generator (i : Bool) := L (t i) * R b * (L (t i))⁻¹ * R b
  let f : FreeGroup Bool →* Subgroup.amalgamatedProductAlong e :=
    FreeGroup.lift generator
  let initialPart (i sign : Bool) :=
    if sign then L (t i) else R (b⁻¹) * L (t i)
  let middle (sign : Bool) := if sign then R b else R (b⁻¹)
  let finalPart (i sign : Bool) :=
    if sign then L ((t i)⁻¹) * R b else L ((t i)⁻¹)
  have ht_inv (i : Bool) : (t i)⁻¹ ∉ A := fun h ↦ ht i (A.inv_mem_iff.mp h)
  have hb_inv : b⁻¹ ∉ B := fun h ↦ hb (B.inv_mem_iff.mp h)
  have expand (i sign : Bool) (rest : List (Bool × Bool)) :
      f (FreeGroup.mk ((i, sign) :: rest)) =
        initialPart i sign * (middle sign * (finalPart i sign * f (FreeGroup.mk rest))) := by
    change FreeGroup.lift generator (FreeGroup.mk ((i, sign) :: rest)) = _
    rw [FreeGroup.lift_mk, List.map_cons, List.prod_cons]
    change (bif sign then generator i else (generator i)⁻¹) * f (FreeGroup.mk rest) = _
    cases sign <;>
      simp only [Bool.cond_false, Bool.cond_true, generator, initialPart, middle, finalPart,
        Bool.false_eq_true, ite_false, ite_true, L.map_inv, R.map_inv, mul_inv_rev, inv_inv,
        mul_assoc]
  have addMiddle (sign : Bool) {z : Subgroup.amalgamatedProductAlong e}
      (h : HasOutsideWord e (some false) z) :
      HasOutsideWord e (some true) (middle sign * z) := by
    cases sign
    · exact prependRight e h (by decide) hb_inv
    · exact prependRight e h (by decide) hb
  -- Strip the initial part and retain the first interior right syllable. At a change of
  -- sign, the left syllables fuse using the separation of the two representatives.
  have core (rest : List (Bool × Bool)) : ∀ i sign : Bool,
      FreeGroup.IsReduced ((i, sign) :: rest) →
      HasOutsideWord e (some true)
        (middle sign * (finalPart i sign * f (FreeGroup.mk rest))) := by
    induction rest with
    | nil =>
      intro i sign _
      have hf : f (FreeGroup.mk []) = 1 := map_one f
      apply addMiddle
      cases sign
      · simpa [finalPart, L, hf] using
          prependLeft e (emptyOutsideWord e) (by decide) (ht_inv i)
      · have h : L ((t i)⁻¹) * (R b * 1) = finalPart i true * f (FreeGroup.mk []) := by
          calc
            L ((t i)⁻¹) * (R b * 1) = L ((t i)⁻¹) * R b :=
              congrArg (L ((t i)⁻¹) * ·) (mul_one (R b))
            _ = finalPart i true * 1 := rfl
            _ = finalPart i true * f (FreeGroup.mk []) :=
              congrArg (finalPart i true * ·) hf.symm
        exact Eq.mp (congrArg (HasOutsideWord e (some false)) h)
          (prependLeft e (prependRight e (emptyOutsideWord e) (by decide) hb)
            (by decide) (ht_inv i))
    | cons letter rest ih =>
      obtain ⟨j, next⟩ := letter
      intro i sign h
      obtain ⟨hstep, htail⟩ := List.isChain_cons_cons.mp h
      let z := middle next * (finalPart j next * f (FreeGroup.mk rest))
      have hz : HasOutsideWord e (some true) z := ih j next htail
      rw [expand]
      change HasOutsideWord e (some true)
        (middle sign * (finalPart i sign * (initialPart j next * z)))
      apply addMiddle
      cases sign <;> cases next
      · simpa only [initialPart, finalPart, Bool.false_eq_true, ite_false, L, R, mul_assoc] using
          prependLeft e
            (prependRight e (prependLeft e hz (by decide) (ht j)) (by decide) hb_inv)
            (by decide) (ht_inv i)
      · have hij : i ≠ j := fun hEq ↦ Bool.false_ne_true (hstep hEq)
        simpa only [initialPart, finalPart, Bool.false_eq_true, ite_false, ite_true, L, map_mul,
          mul_assoc] using prependLeft e hz (by decide) (hsep i j hij)
      · have hij : i ≠ j := fun hEq ↦ Bool.false_ne_true (hstep hEq).symm
        have hcancel : finalPart i true * (initialPart j false * z) = L ((t i)⁻¹ * t j) * z := by
          simp only [finalPart, initialPart, Bool.false_eq_true, ite_false, ite_true,
            R.map_inv, mul_assoc, mul_inv_cancel_left]
          rw [← mul_assoc]
          exact congrArg (· * z) (map_mul L ((t i)⁻¹) (t j)).symm
        rw [hcancel]
        exact prependLeft e hz (by decide) (hsep i j hij)
      · simpa only [initialPart, finalPart, ite_true, L, R, mul_assoc] using
          prependLeft e
            (prependRight e (prependLeft e hz (by decide) (ht j)) (by decide) hb)
            (by decide) (ht_inv i)
  change Function.Injective f
  apply (injective_iff_map_eq_one f).mpr
  intro g hg
  have hred : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
  rw [← FreeGroup.mk_toWord (x := g)] at hg
  cases heq : g.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.mp heq
  | cons letter rest =>
    obtain ⟨i, sign⟩ := letter
    rw [heq] at hg hred
    rw [expand] at hg
    have hw := core rest i sign hred
    have hp := prependLeft e hw (by decide) (ht i)
    cases sign
    · exact (outsideWord_ne_one e (prependRight e hp (by decide) hb_inv)
        ((mul_assoc (R (b⁻¹)) (L (t i)) _).symm.trans hg)).elim
    · exact (outsideWord_ne_one e hp (by simpa [initialPart, L] using hg)).elim

/-- The amalgamated free product along `e : A ≃* B` is SQ-universal if `x` and `y`
represent distinct nonidentity left cosets of `A` and `b` lies outside `B`. -/
theorem isSQUniversal_of_left_coset_reps (x y : H) (b : K)
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x⁻¹ * y ∉ A) (hb : b ∉ B) :
    IsSQUniversal.{max u v, w} (Subgroup.amalgamatedProductAlong e) := by
  let t (i : Bool) := if i then y else x
  have ht (i : Bool) : t i ∉ A := by
    cases i
    · exact hx
    · exact hy
  have hyx : y⁻¹ * x ∉ A := by
    intro h
    apply hxy
    simpa [mul_inv_rev] using A.inv_mem h
  have hsep (i j : Bool) (hij : i ≠ j) : (t i)⁻¹ * t j ∉ A := by
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hxy
    · exact hyx
    · exact (hij rfl).elim
  apply IsSQUniversal.of_freeGroup_nat_embedding
    ((FreeGroup.lift fun i ↦ left e (t i) * right e b * (left e (t i))⁻¹ * right e b).comp
      FreeGroup.countableRankEmbedding)
  exact (lift_alternating_injective e t b ht hsep hb).comp
    FreeGroup.countableRankEmbedding_injective

/-- If `H` is free, `A ≤ H` is finitely generated of infinite index, and `A' ≤ K` is
proper, then the free product of `H` and `K` amalgamating `A` with `A'` along
`e : A ≃* A'` is SQ-universal. -/
theorem isSQUniversal_of_freeGroup_fg_infiniteIndex [IsFreeGroup H]
    (A : Subgroup H) (hA_fg : A.FG) (hA_quotient : Infinite (H ⧸ A))
    (A' : Subgroup K) (hA'_proper : A' < ⊤) (e : A ≃* A') :
    IsSQUniversal.{max u v, w} (Subgroup.amalgamatedProductAlong e) := by
  let identityCoset : H ⧸ A := QuotientGroup.mk (1 : H)
  have hinfinite : (Set.univ : Set (H ⧸ A)).Infinite :=
    Set.infinite_univ_iff.mpr hA_quotient
  obtain ⟨qx, _, hqx⟩ := hinfinite.exists_notMem_finite (Set.finite_singleton identityCoset)
  obtain ⟨qy, _, hqy⟩ := hinfinite.exists_notMem_finite
    (Set.finite_insert.mpr (Set.finite_singleton identityCoset) :
      ({qx, identityCoset} : Set (H ⧸ A)).Finite)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective qx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective qy
  obtain ⟨b, _, hb⟩ := IsConcreteLE.exists_of_lt hA'_proper
  have mk_eq_identity {z : H} (hz : z ∈ A) : (QuotientGroup.mk z : H ⧸ A) = identityCoset := by
    symm
    exact QuotientGroup.eq.mpr (by simpa only [inv_one, one_mul] using hz)
  intro L _ _
  apply isSQUniversal_of_left_coset_reps e x y b _ _ _ hb
  · intro hx
    exact hqx (Set.mem_singleton_iff.mpr (mk_eq_identity hx))
  · intro hy
    exact hqy (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (mk_eq_identity hy)))
  · intro hxy
    have hEq : QuotientGroup.mk x = (QuotientGroup.mk y : H ⧸ A) := QuotientGroup.eq.mpr hxy
    exact hqy (hEq ▸ Set.mem_insert _ _)

end Subgroup.amalgamatedProductAlong

/-- Amalgamating `A ≤ H` with `B ≤ K` along `e` gives an SQ-universal free product
when `B` is proper and `A` admits a blocking pair in `H`. -/
theorem isSQUniversal_amalgamatedProductAlong_of_exists_blockingPair
    {H : Type u} {K : Type v} [Group H] [Group K]
    (A : Subgroup H) (B : Subgroup K) (e : A ≃* B) (hB_proper : B < ⊤)
    (hblocking : ∃ x₁ x₂, A.IsBlockingPair x₁ x₂) :
    IsSQUniversal.{max u v, w} (Subgroup.amalgamatedProductAlong e) := by
  obtain ⟨b, _, hb⟩ := IsConcreteLE.exists_of_lt hB_proper
  obtain ⟨x, y, hpair⟩ := hblocking
  by_cases hA : A = ⊥
  · apply Subgroup.amalgamatedProductAlong.isSQUniversal_of_left_coset_reps e x y b
      hpair.left_not_mem hpair.right_not_mem _ hb
    rw [hA, Subgroup.mem_bot]
    exact fun h ↦ hpair.distinct (inv_mul_eq_one.mp h)
  · obtain ⟨a, ha, ha_ne⟩ : ∃ a ∈ A, a ≠ 1 := by
      by_contra! h
      exact hA ((Subgroup.eq_bot_iff_forall A).mpr h)
    apply Subgroup.amalgamatedProductAlong.isSQUniversal_of_left_coset_reps e x (x * a * x) b
      hpair.left_not_mem _ _ hb
    · simpa using hpair.blocked ha ha_ne (Set.mem_insert x {y}) (Set.mem_insert x {y}) 1 1
    · rw [mul_assoc, inv_mul_cancel_left, A.mul_mem_cancel_left ha]
      exact hpair.left_not_mem
