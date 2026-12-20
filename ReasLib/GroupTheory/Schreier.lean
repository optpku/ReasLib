/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Schreier

/-!
# Schreier's rank bound

If a finitely generated group has rank at most `n`, a subgroup of finite
index `d` has rank at most `d * (n - 1) + 1`. The proof chooses right
coset representatives so that at least `d - 1` pairs of a representative
and a generator give a product that is itself a chosen representative.
The corresponding Schreier generators are trivial and can be omitted
from the count.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 3.
-/

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

private theorem exists_schreier_transversal [DecidableEq G] (H : Subgroup G)
    [H.FiniteIndex] {S : Finset G} (hS : closure (S : Set G) = ⊤) :
    ∃ R : Finset G, IsComplement (H : Set G) R ∧ 1 ∈ R ∧
      R.card ≤ ((R ×ˢ S).filter fun p => p.1 * p.2 ∈ R).card + 1 := by
  let rightCoset : G → G ⧸ H := fun g =>
    QuotientGroup.quotientRightRelEquivQuotientLeftRel H (Quotient.mk'' g)
  have coset_eq (x y : G) : rightCoset x = rightCoset y ↔ y * x⁻¹ ∈ H :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).injective.eq_iff.trans
      (Quotient.eq''.trans QuotientGroup.rightRel_apply)
  -- Count positive-generator edges whose endpoints are both chosen representatives.
  let edges (R : Finset G) := (R ×ˢ S).filter fun p => p.1 * p.2 ∈ R
  have grow (R : Finset G) (hR : 1 ∈ R) (hinj : Set.InjOn rightCoset (R : Set G))
      (hcount : R.card ≤ (edges R).card + 1) (hsmall : R.card < H.index) :
      ∃ T : Finset G, 1 ∈ T ∧ Set.InjOn rightCoset (T : Set G) ∧
        T.card ≤ (edges T).card + 1 ∧ T.card = R.card + 1 := by
    let covered (x : G) : Prop := ∃ r ∈ R, x * r⁻¹ ∈ H
    have extend (t : G) (ht : ¬ covered t) (p : G × G) (hpS : p.2 ∈ S)
        (hstart : p.1 ∈ insert t R) (hend : p.1 * p.2 ∈ insert t R)
        (hnew : p.1 = t ∨ p.1 * p.2 = t) :
        ∃ T : Finset G, 1 ∈ T ∧ Set.InjOn rightCoset (T : Set G) ∧
          T.card ≤ (edges T).card + 1 ∧ T.card = R.card + 1 := by
      have htR : t ∉ R := fun hr => ht ⟨t, hr, by simp⟩
      refine ⟨insert t R, Finset.mem_insert_of_mem hR, ?_, ?_, Finset.card_insert_of_notMem htR⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxt | hx <;> rcases hy with hyt | hy
        · exact hxt.trans hyt.symm
        · rw [hxt] at hxy
          exact (ht ⟨y, hy, (coset_eq y t).mp hxy.symm⟩).elim
        · rw [hyt] at hxy
          exact (ht ⟨x, hx, (coset_eq x t).mp hxy⟩).elim
        · exact hinj hx hy hxy
      · -- The new edge has an endpoint outside R, and every previous edge remains.
        have hlt : (edges R).card < (edges (insert t R)).card := by
          apply Finset.card_lt_card
          apply lt_of_le_of_ne
          · intro q hq
            simp only [edges, Finset.mem_filter, Finset.mem_product] at hq ⊢
            exact ⟨⟨Finset.mem_insert_of_mem hq.1.1, hq.1.2⟩,
              Finset.mem_insert_of_mem hq.2⟩
          · intro heq
            have hp : p ∈ edges (insert t R) := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hstart, hpS⟩, hend⟩
            rw [← heq] at hp
            obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hp
            exact hnew.elim (fun h => htR (h ▸ (Finset.mem_product.mp ha).1))
              (fun h => htR (h ▸ hb))
        rw [Finset.card_insert_of_notMem htR]
        omega
    by_contra h
    have forward (r : G) (hr : r ∈ R) (s : G) (hs : s ∈ S) : covered (r * s) := by
      by_contra hn
      exact h (extend (r * s) hn (r, s) hs (Finset.mem_insert_of_mem hr)
        (Finset.mem_insert_self _ _) (Or.inr rfl))
    have backward (r : G) (hr : r ∈ R) (s : G) (hs : s ∈ S) : covered (r * s⁻¹) := by
      by_contra hn
      have he : r * s⁻¹ * s = r := inv_mul_cancel_right _ _
      exact h (extend (r * s⁻¹) hn (r * s⁻¹, s) hs (Finset.mem_insert_self _ _)
        (show r * s⁻¹ * s ∈ insert (r * s⁻¹) R by
          rw [he]
          exact Finset.mem_insert_of_mem hr) (Or.inl rfl))
    -- If no edge can extend R in either direction, generation reaches only covered cosets.
    have allCovered (g : G) : covered g := by
      refine closure_induction_right (p := fun x _ => covered x) ?_ ?_ ?_
        (hS ▸ mem_top g : g ∈ closure (S : Set G))
      · exact ⟨1, hR, by simp⟩
      · rintro x - s hs ⟨r, hr, hxr⟩
        obtain ⟨t, ht, hrt⟩ := forward r hr s hs
        refine ⟨t, ht, ?_⟩
        convert H.mul_mem hxr hrt using 1
        group
      · rintro x - s hs ⟨r, hr, hxr⟩
        obtain ⟨t, ht, hrt⟩ := backward r hr s hs
        refine ⟨t, ht, ?_⟩
        convert H.mul_mem hxr hrt using 1
        group
    have surj : Function.Surjective (fun r : R => rightCoset r) := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨r, hr, hgr⟩ := allCovered g⁻¹
      refine ⟨⟨r, hr⟩, ((coset_eq r g⁻¹).mpr hgr).trans ?_⟩
      simp [rightCoset, QuotientGroup.quotientRightRelEquivQuotientLeftRel]
    have hc := Nat.card_le_card_of_surjective _ surj
    rw [← index_eq_card, Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (FiniteIndex.index_ne_zero (H := H))
  have build (j : ℕ) (hj : j ≤ k) :
      ∃ R : Finset G, 1 ∈ R ∧ Set.InjOn rightCoset (R : Set G) ∧
        R.card ≤ (edges R).card + 1 ∧ R.card = j + 1 := by
    induction j with
    | zero => exact ⟨{1}, by simp, by simp [Set.InjOn], by simp, by simp⟩
    | succ j ih =>
      obtain ⟨R, hr, hi, hc, hs⟩ := ih (by omega)
      obtain ⟨T, ht, hti, htc, hts⟩ := grow R hr hi hc (by omega)
      exact ⟨T, ht, hti, htc, by omega⟩
  obtain ⟨R, hr, hi, hc, hs⟩ := build k le_rfl
  refine ⟨R, isComplement_subgroup_left_iff_bijective.mpr ?_, hr, hc⟩
  have hinj : Function.Injective (fun r : R => rightCoset r) :=
    fun a b h => Subtype.ext (hi a.property b.property h)
  have hbij := hinj.bijective_of_nat_card_le
    (show Nat.card (G ⧸ H) ≤ Nat.card R by
      rw [← index_eq_card, Nat.card_eq_fintype_card, Fintype.card_coe, hk, hs])
  exact ((QuotientGroup.quotientRightRelEquivQuotientLeftRel H).bijective.of_comp_iff' _).mp hbij

/-- The sharp Schreier bound: if the finitely generated group `G` has rank at most `n`
and `H` has finite index in `G`, then `H` has rank at most `H.index * (n - 1) + 1`.
A right transversal chosen along a spanning tree makes the corresponding Schreier
generators equal to the identity. -/
public theorem rank_le_schreier_bound [Group.FG G] (H : Subgroup G) [H.FiniteIndex]
    {n : ℕ} (hG : Group.rank G ≤ n) :
    Group.rank H ≤ H.index * (n - 1) + 1 := by
  classical
  by_cases hzero : Group.rank G = 0
  · have h := H.rank_le_index_mul_rank
    rw [hzero, mul_zero] at h
    exact h.trans (Nat.zero_le _)
  obtain ⟨S, hcard, hS⟩ := Group.rank_spec G
  obtain ⟨R, hR, hR1, hcount⟩ := exists_schreier_transversal H hS
  let pairs := R ×ˢ S
  let internalPair (p : G × G) : Prop := p.1 * p.2 ∈ R
  let gen (g : G) : H := ⟨g * (hR.toRightFun g : G)⁻¹, hR.mul_inv_toRightFun_mem g⟩
  let T := (pairs.filter fun p => ¬ internalPair p).image fun p => gen (p.1 * p.2)
  have trivialGen (g : G) (hg : g ∈ R) : gen g = 1 := by
    have hrep : hR.toRightFun g = ⟨g, hg⟩ :=
      (isComplement_iff_existsUnique_mul_inv_mem.mp hR g).unique
        (hR.mul_inv_toRightFun_mem g) (by simp)
    apply Subtype.ext
    change g * (hR.toRightFun g : G)⁻¹ = 1
    rw [hrep]
    exact mul_inv_cancel g
  have hT : closure (T : Set H) = ⊤ := by
    rw [eq_top_iff, ← closure_mul_image_eq_top' hR hR1 hS]
    rw [closure_le]
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨r, hr, s, hs, rfl⟩ := Finset.mem_mul.mp hg
    by_cases h : internalPair (r, s)
    · change gen (r * s) ∈ _
      rw [trivialGen (r * s) h]
      exact one_mem _
    · apply subset_closure
      exact Finset.mem_image.mpr ⟨(r, s),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hs⟩, h⟩, rfl⟩
  have hRcard : R.card = H.index := by
    rw [← hR.card_right]
    change R.card = Nat.card (↥R)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hpartition := Finset.card_filter_add_card_filter_not (s := pairs) internalPair
  change R.card ≤ (pairs.filter internalPair).card + 1 at hcount
  have hmul : pairs.card = H.index * Group.rank G := by
    rw [Finset.card_product, hRcard, hcard]
  have hpositive : 1 ≤ Group.rank G := Nat.one_le_iff_ne_zero.mpr hzero
  have hsplit : H.index * Group.rank G = H.index * (Group.rank G - 1) + H.index := by
    conv_lhs => rw [← Nat.sub_add_cancel hpositive]
    rw [Nat.mul_add, Nat.mul_one]
  calc
    Group.rank H ≤ T.card := Group.rank_le hT
    _ ≤ (pairs.filter fun p => ¬ internalPair p).card := Finset.card_image_le
    _ ≤ H.index * (Group.rank G - 1) + 1 := by omega
    _ ≤ H.index * (n - 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hG 1)) 1

end Subgroup
