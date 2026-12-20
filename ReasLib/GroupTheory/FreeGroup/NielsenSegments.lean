/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import ReasLib.GroupTheory.FreeGroup.Nielsen

import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import all ReasLib.GroupTheory.FreeGroup.Nielsen

/-!
# Cancellation and surviving segments in Nielsen reduction

Each word in a Nielsen-reduced set or its inverse has a nonempty middle
segment that survives in the reduced product whenever consecutive factors
are never mutual inverses. The module also shows how a failure of the
Nielsen triple inequality forces cancellation of both halves of the middle
word under the pair inequalities. In finite rank, every finite list can
be transformed by Nielsen moves into a list with Nielsen-reduced range.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

public section

universe u

open FreeGroup
open scoped Pointwise Symmetrization

namespace FreeGroup.IsNReduced

variable {X : Type u} [DecidableEq X]
variable {U : Set (FreeGroup X)}


private theorem cancelBoundary (l r : List (X × Bool))
    (hl : IsReduced (invRev l)) (hr : IsReduced r) :
    ∃ c a b, l = c ++ a ∧ r = c ++ b ∧ IsReduced (invRev a ++ b) := by
  induction l generalizing r with
  | nil => exact ⟨[], [], r, rfl, rfl, by simpa using hr⟩
  | cons x xs ih =>
    cases r with
    | nil => exact ⟨[], x :: xs, [], rfl, rfl, by simpa using hl⟩
    | cons y ys =>
      by_cases h : x = y
      · subst y
        have hxs : IsReduced (invRev xs) := hl.infix ⟨[], invRev [x], by simpa only [List.nil_append] using (invRev_cons (a := x) (L := xs)).symm⟩
        obtain ⟨c, a, b, ha, hb, hred⟩ := ih ys hxs hr.tail
        exact ⟨x :: c, a, b, by simp [ha], by simp [hb], hred⟩
      · refine ⟨[], x :: xs, y :: ys, rfl, rfl, ?_⟩
        have hxy : IsReduced (invRev [x] ++ [y]) := by
          rcases x with ⟨i, bi⟩
          rcases y with ⟨j, bj⟩
          simp only [invRev, List.reverse_singleton, List.map_singleton, List.singleton_append,
            isReduced_cons_cons, IsReduced.singleton, and_true]
          intro hij
          subst j
          cases bi <;> cases bj <;> simp_all
        have hright := IsReduced.append_overlap hxy hr (List.cons_ne_nil y [])
        rw [invRev_cons]
        exact IsReduced.append_overlap (by rw [← invRev_cons]; exact hl)
          (by simpa only [List.append_assoc, List.singleton_append] using hright) ((List.length_eq_zero_iff.not.mp (by rw [invRev_length]; exact Nat.one_ne_zero)))


private structure Boundary (u v : FreeGroup X) where
  left : List (X × Bool)
  common : List (X × Bool)
  right : List (X × Bool)
  hu : u.toWord = left ++ invRev common
  hv : v.toWord = common ++ right
  red : IsReduced (left ++ right)

private theorem boundaryExists (u v : FreeGroup X) : Nonempty (Boundary u v) := by
  obtain ⟨c, a, b, ha, hb, hr⟩ := cancelBoundary (invRev u.toWord) v.toWord
    (by simpa using (isReduced_toWord (x := u))) isReduced_toWord
  exact ⟨⟨invRev a, c, b, by
    simpa only [invRev_append, invRev_invRev] using congrArg invRev ha, hb, hr⟩⟩

private theorem boundaryWord {u v : FreeGroup X} (d : Boundary u v) :
    (u * v).toWord = d.left ++ d.right := by
  have he : u * v = FreeGroup.mk (d.left ++ d.right) := by
    conv_lhs => rw [← mk_toWord (x := u), ← mk_toWord (x := v), d.hu, d.hv]
    simp only [← mul_mk, ← inv_mk, mul_assoc, inv_mul_cancel_left]
  rw [he, toWord_mk, d.red.reduce_eq]

private theorem boundaryLen {U : Set (FreeGroup X)} (hU : IsNReduced U)
    {u v : FreeGroup X} (hu : u ∈ U^{±1}) (hv : v ∈ U^{±1}) (huv : u * v ≠ 1)
    (d : Boundary u v) : 2 * d.common.length ≤ u.norm ∧ 2 * d.common.length ≤ v.norm := by
  have h := hU.n1 hu hv huv
  have h₁ := congrArg List.length d.hu
  have h₂ := congrArg List.length d.hv
  have h₃ := congrArg List.length (boundaryWord d)
  simp only [List.length_append, invRev_length] at h₁ h₂ h₃
  unfold norm at *
  omega

private theorem tripleWord {u v w : FreeGroup X} (d : Boundary u v) (e : Boundary v w)
    (h : d.common.length + e.common.length < v.norm) :
    ∃ m : List (X × Bool), v.toWord = d.common ++ m ++ invRev e.common ∧
      (u * v * w).toWord = d.left ++ m ++ e.right := by
  have hlen := congrArg List.length e.hu
  simp only [List.length_append, invRev_length] at hlen
  unfold norm at h
  let m := e.left.drop d.common.length
  have hsplit : e.left = d.common ++ m := by
    have ht := congrArg (List.take d.common.length) (d.hv.symm.trans e.hu)
    rw [List.take_append_of_le_length le_rfl, List.take_length,
      List.take_append_of_le_length (by omega)] at ht
    simpa only [← ht, m] using (List.take_append_drop d.common.length e.left).symm
  have hm : m ≠ [] := by
    intro he
    have he' := congrArg List.length hsplit
    simp [he, m] at he'
    omega
  have hv : v.toWord = d.common ++ m ++ invRev e.common := by rw [e.hu, hsplit]
  have hd : d.right = m ++ invRev e.common := by
    apply List.append_cancel_left (as := d.common)
    simpa only [List.append_assoc] using d.hv.symm.trans hv
  have hl : IsReduced (d.left ++ m) :=
    d.red.infix ⟨[], invRev e.common, by simp only [hd, List.nil_append, List.append_assoc]⟩
  have hr : IsReduced (m ++ e.right) :=
    e.red.infix ⟨d.common, [], by simp only [hsplit, List.append_nil, List.append_assoc]⟩
  have hred := IsReduced.append_overlap hl hr hm
  have heq : u * v * w = FreeGroup.mk (d.left ++ m ++ e.right) := by
    conv_lhs => rw [← mk_toWord (x := u), ← mk_toWord (x := v), ← mk_toWord (x := w),
      d.hu, hv, e.hv]
    simp only [← mul_mk, ← inv_mk, mul_assoc, inv_mul_cancel_left]
  exact ⟨m, hv, by rw [heq, toWord_mk, hred.reduce_eq]⟩

/-- Under the Nielsen pair inequality, a failure of the triple inequality forces
both boundaries to cancel exactly half of the middle word. -/
theorem half_cancellation_of_n2_failure
    (u v w : FreeGroup X)
    (huv : max u.norm v.norm ≤ (u * v).norm)
    (hvw : max v.norm w.norm ≤ (v * w).norm)
    (h : ((u * v * w).norm : ℤ) ≤ (u.norm : ℤ) - v.norm + w.norm) :
    ∃ a b c d : List (X × Bool),
      u.toWord = a ++ invRev b ∧ v.toWord = b ++ c ∧ w.toWord = invRev c ++ d ∧
      (u * v).toWord = a ++ c ∧ (v * w).toWord = b ++ d ∧
      2 * b.length = v.norm ∧ b.length = c.length := by
  obtain ⟨left⟩ := boundaryExists u v
  obtain ⟨right⟩ := boundaryExists v w
  have lu := congrArg List.length left.hu
  have lv := congrArg List.length left.hv
  have rv := congrArg List.length right.hu
  have rw' := congrArg List.length right.hv
  have lp := congrArg List.length (boundaryWord left)
  have rp := congrArg List.length (boundaryWord right)
  simp only [List.length_append, invRev_length] at lu lv rv rw' lp rp
  unfold norm at huv hvw h ⊢
  have hb : 2 * left.common.length ≤ v.toWord.length := by omega
  have hc : 2 * right.common.length ≤ v.toWord.length := by omega
  have hFull : left.common.length + right.common.length = v.toWord.length := by
    by_contra hne
    have hlt : left.common.length + right.common.length < v.toWord.length := by omega
    obtain ⟨m, hm, hp⟩ := tripleWord left right hlt
    have lm := congrArg List.length hm
    have lprod := congrArg List.length hp
    simp only [List.length_append, invRev_length] at lm lprod
    omega
  have he : right.left = left.common :=
    (List.append_inj (right.hu.symm.trans left.hv) (by omega)).1
  have he' : left.right = invRev right.common := by
    apply List.append_cancel_left (as := left.common)
    simpa only [he] using left.hv.symm.trans right.hu
  exact ⟨left.left, left.common, invRev right.common, right.right, left.hu,
    by simpa only [he] using right.hu, by rw [invRev_invRev]; exact right.hv,
    by rw [boundaryWord left, he'], by rw [boundaryWord right, he],
    by omega, by rw [invRev_length]; omega⟩


private def halfScore (base : ℕ) (digit : X × Bool → ℕ) (l : List (X × Bool)) : ℕ :=
  Nat.ofDigits base ((l.take (l.length / 2)).map digit)

omit [DecidableEq X] in
private theorem halfScore_append_lt (base : ℕ) (digit : X × Bool → ℕ)
    {a b t : List (X × Bool)} (hlen : a.length = b.length)
    (ht : a.length ≤ t.length)
    (h : Nat.ofDigits base (a.map digit) < Nat.ofDigits base (b.map digit)) :
    halfScore base digit (a ++ t) < halfScore base digit (b ++ t) := by
  unfold halfScore
  simp only [List.length_append, ← hlen]
  have ha : a.length ≤ (a.length + t.length) / 2 := by omega
  have hb : b.length ≤ (a.length + t.length) / 2 := by omega
  simp only [List.take_append, List.take_of_length_le ha, List.take_of_length_le hb,
    List.map_append, Nat.ofDigits_append, List.length_map, ← hlen]
  exact Nat.add_lt_add_right h _

omit [DecidableEq X] in
private theorem halfScore_append_eq (base : ℕ) (digit : X × Bool → ℕ)
    {t a b : List (X × Bool)} (hlen : a.length = b.length) (ht : a.length ≤ t.length) :
    halfScore base digit (t ++ a) = halfScore base digit (t ++ b) := by
  unfold halfScore
  simp only [List.length_append, hlen]
  have hh : (t.length + b.length) / 2 ≤ t.length := by omega
  rw [List.take_append_of_le_length hh, List.take_append_of_le_length hh]

private def endScore (base : ℕ) (digit : X × Bool → ℕ) (g : FreeGroup X) : ℕ :=
  halfScore base digit g.toWord + halfScore base digit g⁻¹.toWord

/-- A genuine failure of N2 yields a length-preserving multiplication that decreases
the sum of the numeric codes of the two half-word prefixes. -/
private theorem decrease_of_n2_failure (base : ℕ) (digit : X × Bool → ℕ)
    (hbase : 1 < base) (hdigit : ∀ x, digit x < base) (hinj : Function.Injective digit)
    (u v w : FreeGroup X) (hv1 : v ≠ 1)
    (huv : max u.norm v.norm ≤ (u * v).norm)
    (hvw : max v.norm w.norm ≤ (v * w).norm)
    (h : ((u * v * w).norm : ℤ) ≤ (u.norm : ℤ) - v.norm + w.norm) :
    ((u * v).norm = u.norm ∧ endScore base digit (u * v) < endScore base digit u) ∨
    ((v * w).norm = w.norm ∧ endScore base digit (v * w) < endScore base digit w) := by
  obtain ⟨a, b, c, d, hu, hv, hw, hp, hq, hb, hbc⟩ :=
    half_cancellation_of_n2_failure u v w huv hvw h
  have he : invRev c ≠ b := by
    intro he
    apply hv1
    calc
      v = FreeGroup.mk (b ++ c) := (congrArg FreeGroup.mk hv).symm ▸ mk_toWord.symm
      _ = 1 := by rw [← he, ← mul_mk, ← inv_mk, inv_mul_cancel]
  have hs : Nat.ofDigits base ((invRev c).map digit) ≠ Nat.ofDigits base (b.map digit) := by
    intro heq
    apply he
    apply List.map_injective_iff.mpr hinj
    exact Nat.ofDigits_inj_of_len_eq hbase (by simp [invRev_length, hbc])
      (fun x hx ↦ by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hdigit y)
      (fun x hx ↦ by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hdigit y) heq
  have ha : b.length ≤ a.length := by
    have hlen := congrArg List.length hp
    simp only [List.length_append] at hlen
    unfold norm at huv hb
    omega
  have hdl : b.length ≤ d.length := by
    have hlen := congrArg List.length hq
    simp only [List.length_append] at hlen
    unfold norm at hvw hb
    omega
  rcases lt_or_gt_of_ne hs with hleft | hright
  · left
    constructor
    · unfold norm
      simp [hp, hu, invRev_length, hbc]
    · unfold endScore
      simp only [toWord_inv, hp, hu, invRev_append, invRev_invRev]
      rw [halfScore_append_eq base digit (a := c) (b := invRev b) (by simp [invRev_length, hbc])
        (by omega)]
      exact Nat.add_lt_add_left (halfScore_append_lt base digit (by simp [invRev_length, hbc])
        (by simpa only [invRev_length, ← hbc] using ha) hleft) _
  · right
    constructor
    · unfold norm
      simp [hq, hw, invRev_length, hbc]
    · unfold endScore
      simp only [toWord_inv, hq, hw, invRev_append, invRev_invRev]
      rw [halfScore_append_eq base digit (a := invRev b) (b := c) (by simp [invRev_length, hbc])
        (by simpa only [invRev_length, ← hbc] using hdl)]
      exact Nat.add_lt_add_right (halfScore_append_lt base digit
        (by simp [invRev_length, hbc]) hdl hright) _

private theorem sum_set_add {A : Type*} (f : A → ℕ) {V : List A}
    (i : Fin V.length) (x : A) :
    ((V.set i x).map f).sum + f (V.get i) = (V.map f).sum + f x := by
  induction V with
  | nil => exact Fin.elim0 i
  | cons y V ih =>
    cases i using Fin.cases with
    | zero => simp; omega
    | succ i =>
      have hh := ih i
      simp at hh ⊢
      omega

/-- A finite list in a finitely generated free group can be Nielsen-reduced. -/
theorem exists_nielsen_transform_to_n_reduced_of_finite [Finite X]
    (U : List (FreeGroup X)) :
    ∃ V, nielsen_transforms_to U V ∧ IsNReduced (Set.range V.get) := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite (X × Bool)
  let digit (x : X × Bool) := (Fintype.equivFin (X × Bool) x).val
  let base := Fintype.card (X × Bool) + 2
  let score := endScore base digit
  have hinj : Function.Injective digit := fun _ _ h ↦ (Fintype.equivFin _).injective (Fin.ext h)
  have hbase : 1 < base := by dsimp [base]; omega
  have hdigit (x : X × Bool) : digit x < base :=
    (Fintype.equivFin (X × Bool) x).isLt.trans_le (Nat.le_add_right _ _)
  have score_inv (x : FreeGroup X) : score x⁻¹ = score x := by
    simp only [score, endScore, inv_inv, Nat.add_comm]
  let cost (V : List (FreeGroup X)) := totalNorm V * (U.length + 1) + V.length
  let P (n : ℕ) := ∃ V, nielsen_transforms_to U V ∧ cost V = n
  have hp : ∃ n, P n := ⟨_, U, .refl, rfl⟩
  let Q (n : ℕ) := ∃ V, nielsen_transforms_to U V ∧ cost V = Nat.find hp ∧
    (V.map score).sum = n
  have hq : ∃ n, Q n := by
    obtain ⟨V, hv, hc⟩ := Nat.find_spec hp
    exact ⟨_, V, hv, hc, rfl⟩
  obtain ⟨V, hv, hc, hs⟩ := Nat.find_spec hq
  have minimal (W : List (FreeGroup X)) (hw : nielsen_transforms_to V W)
      (hn : totalNorm W ≤ totalNorm V) (hl : W.length ≤ V.length)
      (hlt : totalNorm W < totalNorm V ∨ W.length < V.length) : False := by
    have hm := Nat.find_min' hp (show P (cost W) from ⟨W, hv.trans hw, rfl⟩)
    rw [← hc] at hm
    unfold cost at hm
    rcases hlt with hlt | hlt
    · exact (not_lt_of_ge hm) (Nat.add_lt_add_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos _)) hl)
    · exact (not_lt_of_ge hm) (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hn) hlt)
  obtain ⟨h0, h1⟩ := n0_n1_of_minimal V minimal
  refine ⟨V, hv, ⟨fun hg ↦ h0 _ hg, fun hg hh hgh ↦ h1 _ _ hg hh hgh, ?_⟩⟩
  intro u v w hu h_v hw huv hvw
  by_contra! h
  obtain ⟨i, hi⟩ := signed_entry hu
  obtain ⟨j, hj⟩ := signed_entry h_v
  obtain ⟨k, hk⟩ := signed_entry hw
  have distinct {a b : FreeGroup X} {i j : Fin V.length}
      (ha : V.get i = a ∨ V.get i = a⁻¹) (hb : V.get j = b ∨ V.get j = b⁻¹)
      (hab : a * b ≠ 1) (ha1 : a ≠ 1) (heq : (a * b).norm = a.norm ∨ (a * b).norm = b.norm) :
      i ≠ j := by
    rintro rfl
    have hsame : a = b := by
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact ha.symm.trans hb
      · exact (hab (by rw [ha.symm.trans hb]; exact inv_mul_cancel _)).elim
      · exact (hab (by rw [hb.symm.trans ha]; exact mul_inv_cancel _)).elim
      · exact inv_injective (ha.symm.trans hb)
    subst b
    rcases heq with heq | heq <;> exact (norm_lt_norm_square ha1).ne heq.symm
  have contradict {z x : FreeGroup X} (i : Fin V.length)
      (hi : V.get i = x ∨ V.get i = x⁻¹) (hn : z.norm = x.norm)
      (ht : nielsen_transforms_to V (V.set i z)) (hlt : score z < score x) : False := by
    have hn' : (V.get i).norm = x.norm := by rcases hi with hi | hi <;> rw [hi]; simp
    have hs' : score (V.get i) = score x := by rcases hi with hi | hi <;> rw [hi]; simp [score_inv]
    have he := sum_set_add norm i z
    change totalNorm (V.set i z) + (V.get i).norm = totalNorm V + z.norm at he
    have hnorm : totalNorm (V.set i z) = totalNorm V := by omega
    have hcost : cost (V.set i z) = Nat.find hp := by
      rw [← hc]
      simp [cost, hnorm]
    have hless := sum_set_add score i z
    have hmin := Nat.find_min' hq (show Q _ from ⟨_, hv.trans ht, hcost, rfl⟩)
    omega
  rcases decrease_of_n2_failure base digit hbase hdigit hinj u v w (h0 _ h_v)
    (h1 _ _ hu h_v huv) (h1 _ _ h_v hw hvw) h with ⟨hn, hlt⟩ | ⟨hn, hlt⟩
  · exact contradict i hi hn
      (nielsen_transforms_to_set_signed_mul (distinct hi hj huv (h0 _ hu) (Or.inl hn)) hi hj) hlt
  · have hkj := (distinct hj hk hvw (h0 _ h_v) (Or.inr hn)).symm
    have hinv {l : Fin V.length} {a : FreeGroup X}
        (ha : V.get l = a ∨ V.get l = a⁻¹) : V.get l = a⁻¹ ∨ V.get l = (a⁻¹)⁻¹ := by
      simpa only [inv_inv] using ha.symm
    have ht := nielsen_transforms_to_set_signed_mul hkj (hinv hk) (hinv hj)
    have ht' : nielsen_transforms_to (V.set k (w⁻¹ * v⁻¹)) (V.set k (v * w)) := by
      apply Relation.ReflTransGen.single
      left
      refine ⟨k, by simp [k.isLt], ?_⟩
      change V.set k (v * w) = (V.set k (w⁻¹ * v⁻¹)).set k
        ((V.set k (w⁻¹ * v⁻¹))[k.val]'(by simp [k.isLt]))⁻¹
      simp
    exact contradict k hk hn (ht.trans ht') hlt

private theorem noTripleOverlap {U : Set (FreeGroup X)} (hU : IsNReduced U)
    {u v w : FreeGroup X} (hu : u ∈ U^{±1}) (hv : v ∈ U^{±1}) (hw : w ∈ U^{±1})
    (huv : u * v ≠ 1) (hvw : v * w ≠ 1) (d : Boundary u v) (e : Boundary v w) :
    d.common.length + e.common.length < v.norm := by
  have hd := (boundaryLen hU hu hv huv d).2
  have he := (boundaryLen hU hv hw hvw e).1
  by_contra! h
  have heq : d.common.length + e.common.length = v.toWord.length := by
    unfold norm at *
    omega
  have hword : v.toWord = d.common ++ invRev e.common := by
    have hlen : e.left.length = d.common.length := by
      have := congrArg List.length e.hu
      simp only [List.length_append, invRev_length] at this
      omega
    have hleft : e.left = d.common := (List.append_inj (e.hu.symm.trans d.hv) hlen).1
    simpa only [hleft] using e.hu
  have hp : u * v * w = FreeGroup.mk (d.left ++ e.right) := by
    conv_lhs => rw [← mk_toWord (x := u), ← mk_toWord (x := v), ← mk_toWord (x := w),
      d.hu, hword, e.hv]
    simp only [← mul_mk, ← inv_mk, mul_assoc, inv_mul_cancel_left]
  have hbound := norm_mk_le (L₁ := d.left ++ e.right)
  rw [← hp, List.length_append] at hbound
  have h₁ := congrArg List.length d.hu
  have h₂ := congrArg List.length e.hv
  have h₃ := hU.n2 hu hv hw huv hvw
  simp only [List.length_append, invRev_length] at h₁ h₂
  unfold norm at *
  omega

private theorem wordWithPrefix {U : Set (FreeGroup X)} (hU : IsNReduced U)
    (t : List (FreeGroup X)) (u : FreeGroup X)
    (hmem : ∀ v ∈ u :: t, v ∈ U^{±1})
    (hchain : (u :: t).IsChain (fun a b ↦ a * b ≠ 1))
    (p l r : List (X × Bool)) (hu : u.toWord = l ++ r)
    (hred : IsReduced (p ++ r))
    (htrim : ∀ (v : FreeGroup X), t.head? = some v → ∀ d : Boundary u v,
      l.length + d.common.length < u.norm) :
    (FreeGroup.mk p * (FreeGroup.mk l)⁻¹ * (u :: t).prod).toWord =
      p ++ ((FreeGroup.mk l)⁻¹ * (u :: t).prod).toWord := by
  induction t generalizing u p l r with
  | nil =>
    have he : (FreeGroup.mk p * (FreeGroup.mk l)⁻¹ * (u :: []).prod) =
        FreeGroup.mk (p ++ r) := by
      simp only [List.prod_singleton]
      conv_lhs => rw [← mk_toWord (x := u), hu]
      simp only [← mul_mk, mul_assoc, inv_mul_cancel_left]
    rw [he, toWord_mk, hred.reduce_eq]
    have hr : IsReduced r := hred.infix ⟨p, [], by simp⟩
    have hword : (FreeGroup.mk l)⁻¹ * u = FreeGroup.mk r := by
      conv_lhs => rw [← mk_toWord (x := u), hu]
      simp only [← mul_mk, inv_mul_cancel_left]
    rw [List.prod_singleton, hword, toWord_mk, hr.reduce_eq]
  | cons v t ih =>
    obtain ⟨huv, htail⟩ := List.isChain_cons_cons.mp hchain
    have huU := hmem u (by simp)
    have hmemTail (a : FreeGroup X) (ha : a ∈ v :: t) := hmem a (List.mem_cons_of_mem _ ha)
    obtain ⟨d⟩ := boundaryExists u v
    have hsmall := htrim v rfl d
    have hlen := congrArg List.length d.hu
    simp only [List.length_append, invRev_length] at hlen
    have hll : l.length ≤ d.left.length := by
      unfold norm at hsmall
      omega
    let middle := d.left.drop l.length
    have hs : d.left = l ++ middle := by
      have ht := congrArg (List.take l.length) (hu.symm.trans d.hu)
      simp only [List.take_append_of_le_length, le_refl, List.take_length] at ht
      rw [List.take_append_of_le_length hll] at ht
      simpa only [← ht, middle] using (List.take_append_drop l.length d.left).symm
    have hm : middle ≠ [] := by
      intro hh
      have hlen' := congrArg List.length hs
      simp only [hh, List.append_nil] at hlen'
      unfold norm at hsmall
      omega
    have hr : r = middle ++ invRev d.common := by
      apply List.append_cancel_left (as := l)
      simpa only [hs, List.append_assoc] using hu.symm.trans d.hu
    have hpm : IsReduced (p ++ middle) :=
      hred.infix ⟨[], invRev d.common, by simp only [hr, List.nil_append, List.append_assoc]⟩
    have hmr : IsReduced (middle ++ d.right) :=
      d.red.infix ⟨l, [], by simp only [hs, List.append_nil, List.append_assoc]⟩
    have hpnext := IsReduced.append_overlap hpm hmr hm
    have hnextTrim : ∀ z, t.head? = some z → ∀ e : Boundary v z,
        d.common.length + e.common.length < v.norm := by
      intro z hz e
      cases t with
      | nil => simp at hz
      | cons t ts =>
        simp only [List.head?_cons, Option.some.injEq] at hz
        subst z
        exact noTripleOverlap hU huU (hmemTail v (by simp)) (hmemTail t (by simp))
          huv (List.isChain_cons_cons.mp htail).1 d e
    have he (initial : List (X × Bool)) :
        FreeGroup.mk initial * (FreeGroup.mk l)⁻¹ * (u :: v :: t).prod =
        FreeGroup.mk (initial ++ middle) * (FreeGroup.mk d.common)⁻¹ * (v :: t).prod := by
      simp only [List.prod_cons]
      have hword : u = FreeGroup.mk (l ++ middle ++ invRev d.common) := by
        conv_lhs => rw [← FreeGroup.mk_toWord (x := u), hu, hr]
        rw [List.append_assoc]
      conv_lhs => rw [hword]
      simp only [← mul_mk, ← inv_mk, mul_assoc, inv_mul_cancel_left]
    rw [he p, ih v hmemTail htail _ _ _ d.hv hpnext hnextTrim]
    have he' : (FreeGroup.mk l)⁻¹ * (u :: v :: t).prod =
        FreeGroup.mk middle * (FreeGroup.mk d.common)⁻¹ * (v :: t).prod := by
      simpa only [List.nil_append, show FreeGroup.mk ([] : List (X × Bool)) = 1 from rfl,
        one_mul] using he []
    rw [he', ih v hmemTail htail _ _ _ d.hv hmr hnextTrim, List.append_assoc]

private theorem reducedInv {l : List (X × Bool)} (h : IsReduced l) :
    IsReduced (invRev l) := by
  have hw : (FreeGroup.mk l).toWord = l := h.reduce_eq
  rw [← hw, ← toWord_inv]
  exact isReduced_toWord

private def Boundary.flip {u v : FreeGroup X} (d : Boundary u v) : Boundary v⁻¹ u⁻¹ where
  left := invRev d.right
  common := d.common
  right := invRev d.left
  hu := by rw [toWord_inv, d.hv, invRev_append]
  hv := by rw [toWord_inv, d.hu, invRev_append, invRev_invRev]
  red := by rw [← invRev_append]; exact reducedInv d.red

private theorem suffixProduct (hU : IsNReduced U) (u : FreeGroup X) (t : List (FreeGroup X))
    (hmem : ∀ v ∈ u :: t, v ∈ U^{±1})
    (hchain : (u :: t).IsChain (fun a b ↦ a * b ≠ 1))
    (a m b : List (X × Bool)) (hu : u.toWord = a ++ m ++ b)
    (hbound : ∀ v, t.head? = some v → ∀ d : Boundary u v, d.common.length ≤ b.length) :
    (FreeGroup.mk (m ++ b) * t.prod).toWord =
      m ++ (FreeGroup.mk b * t.prod).toWord := by
  cases t with
  | nil =>
    simp only [List.prod_nil, mul_one, toWord_mk]
    have hmb : IsReduced (m ++ b) :=
      (isReduced_toWord (x := u)).infix ⟨a, [], by simp [hu, List.append_assoc]⟩
    have hb : IsReduced b := hmb.infix ⟨m, [], by simp⟩
    rw [hmb.reduce_eq, hb.reduce_eq]
  | cons v t =>
    obtain ⟨d⟩ := boundaryExists u v
    obtain ⟨huv, htail⟩ := List.isChain_cons_cons.mp hchain
    have hc := hbound v rfl d
    have hlen := congrArg List.length (hu.symm.trans d.hu)
    simp only [List.length_append, invRev_length] at hlen
    let q := d.left.drop (a.length + m.length)
    have hs : d.left = a ++ m ++ q := by
      have ht := congrArg (List.take (a ++ m).length) (hu.symm.trans d.hu)
      rw [List.take_append_of_le_length le_rfl, List.take_length,
        List.take_append_of_le_length (by simp only [List.length_append]; omega)] at ht
      rw [List.length_append] at ht
      simpa only [← ht, q, List.length_append] using
        (List.take_append_drop (a ++ m).length d.left).symm
    have hb : b = q ++ invRev d.common := by
      apply List.append_cancel_left (as := a ++ m)
      simpa only [hs, List.append_assoc] using hu.symm.trans d.hu
    have hr : IsReduced ((m ++ q) ++ d.right) :=
      d.red.infix ⟨a, [], by simp only [hs, List.append_nil, List.append_assoc]⟩
    have hr' : IsReduced (q ++ d.right) :=
      hr.infix ⟨m, [], by simp only [List.append_nil, List.append_assoc]⟩
    have htmem (z : FreeGroup X) (hz : z ∈ v :: t) := hmem z (List.mem_cons_of_mem _ hz)
    have htbound (z : FreeGroup X) (hz : t.head? = some z) (e : Boundary v z) :
        d.common.length + e.common.length < v.norm := by
      cases t with
      | nil => simp at hz
      | cons z' ts =>
        simp only [List.head?_cons, Option.some.injEq] at hz
        subst z'
        exact noTripleOverlap hU (hmem u (by simp)) (htmem v (by simp)) (htmem z (by simp))
          huv (List.isChain_cons_cons.mp htail).1 d e
    have he (p : List (X × Bool)) :
        FreeGroup.mk (p ++ b) * (v :: t).prod =
        FreeGroup.mk (p ++ q) * (FreeGroup.mk d.common)⁻¹ * (v :: t).prod := by
      rw [hb, ← List.append_assoc, ← mul_mk, ← inv_mk]
    rw [he m, wordWithPrefix hU t v htmem htail _ _ _ d.hv hr htbound]
    have he' := he []
    simp only [List.nil_append] at he'
    rw [he', wordWithPrefix hU t v htmem htail _ _ _ d.hv hr' htbound, List.append_assoc]

/-- For an N-reduced set of free-group elements, each symmetrized element has a nonempty middle
segment and a prefix decomposition that remains exposed in products without adjacent cancellation. -/
theorem exists_prefix_middle_segments
    (hU : IsNReduced U) :
    ∃ a m : FreeGroup X → List (X × Bool),
      (∀ ⦃u : FreeGroup X⦄, u ∈ U^{±1} → m u ≠ []) ∧
      (∀ ⦃u : FreeGroup X⦄, u ∈ U^{±1} →
        u.toWord = a u ++ m u ++ invRev (a u⁻¹)) ∧
      ∀ (s t : List (FreeGroup X)) (u : FreeGroup X),
        (∀ v ∈ s ++ u :: t, v ∈ U^{±1}) →
        List.IsChain (fun u v : FreeGroup X ↦ u * v ≠ 1) (s ++ u :: t) →
        (s ++ u :: t).prod.toWord =
          ((s.prod * FreeGroup.mk (a u)).toWord ++
            m u ++
            (FreeGroup.mk (invRev (a u⁻¹)) * t.prod).toWord) := by
  classical
  -- Choose the maximal incoming cancellation for each signed word.
  let possible (v : FreeGroup X) (n : ℕ) :=
    n = 0 ∨ ∃ w, w ∈ U^{±1} ∧ w * v ≠ 1 ∧ ∃ d : Boundary w v, d.common.length = n
  let k (v : FreeGroup X) := Nat.findGreatest (possible v) v.norm
  have hspec (v : FreeGroup X) : possible v (k v) :=
    Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (Or.inl rfl)
  have hsym {v : FreeGroup X} (hv : v ∈ U^{±1}) : v⁻¹ ∈ U^{±1} := by
    change v ∈ U ∨ v⁻¹ ∈ U at hv
    change v⁻¹ ∈ U ∨ (v⁻¹)⁻¹ ∈ U
    simpa only [inv_inv] using hv.symm
  have hmax {w v : FreeGroup X} (hw : w ∈ U^{±1}) (hv : v ∈ U^{±1})
      (hwv : w * v ≠ 1) (d : Boundary w v) : d.common.length ≤ k v := by
    have hh := (boundaryLen hU hw hv hwv d).2
    exact Nat.le_findGreatest (by omega) (Or.inr ⟨w, hw, hwv, d, rfl⟩)
  have hswap {v w : FreeGroup X} (h : v * w ≠ 1) : w⁻¹ * v⁻¹ ≠ 1 := by
    intro he
    exact h (by simpa only [mul_inv_rev, inv_inv, inv_one] using congrArg Inv.inv he)
  have hsum {v : FreeGroup X} (hv : v ∈ U^{±1}) : k v + k v⁻¹ < v.norm := by
    have hn : 0 < v.norm := Nat.pos_of_ne_zero fun h ↦ hU.n0 hv (norm_eq_zero.mp h)
    rcases hspec v with h | ⟨w, hw, hwv, d, h⟩ <;>
      rcases hspec v⁻¹ with h' | ⟨z, hz, hzv, e, h'⟩
    · omega
    · have hh := (boundaryLen hU hz (hsym hv) hzv e).2
      rw [norm_inv_eq] at hh
      omega
    · have hh := (boundaryLen hU hw hv hwv d).2
      omega
    · let flipped : Boundary v z⁻¹ :=
        ⟨invRev e.right, e.common, invRev e.left,
          by simpa only [Boundary.flip, inv_inv] using e.flip.hu,
          e.flip.hv, e.flip.red⟩
      have hh := noTripleOverlap hU hw hv (hsym hz) hwv
        (by simpa only [inv_inv] using hswap hzv) d flipped
      change d.common.length + e.common.length < v.norm at hh
      omega
  let a (v : FreeGroup X) := v.toWord.take (k v)
  let m (v : FreeGroup X) := (v.toWord.drop (k v)).take (v.norm - k v - k v⁻¹)
  have hlen (v : FreeGroup X) : (a v).length = k v := by
    exact (List.length_take ..).trans (Nat.min_eq_left (show k v ≤ v.norm from Nat.findGreatest_le _))
  have hmid {v : FreeGroup X} (hv : v ∈ U^{±1}) : m v ≠ [] := by
    have h := hsum hv
    apply List.length_eq_zero_iff.not.mp
    simp only [m, List.length_take, List.length_drop, norm] at h ⊢
    omega
  have hsplit {v : FreeGroup X} (hv : v ∈ U^{±1}) :
      v.toWord = a v ++ m v ++ invRev (a v⁻¹) := by
    have hinvTake (l : List (X × Bool)) (n : ℕ) :
        invRev (l.take n) = (invRev l).drop (l.length - n) := by
      have he := congrArg invRev (List.take_append_drop n l)
      rw [invRev_append] at he
      have hd := congrArg (List.drop (l.length - n)) he
      rw [← List.length_drop (l := l) (i := n), ← invRev_length (L₁ := l.drop n),
        List.drop_left] at hd
      simpa only [invRev_length, List.length_drop] using hd
    have hright : invRev (a v⁻¹) = v.toWord.drop (v.norm - k v⁻¹) := by
      change invRev (v⁻¹.toWord.take (k v⁻¹)) = _
      rw [hinvTake, ← norm, norm_inv_eq, toWord_inv, invRev_invRev]
    have hh := hsum hv
    rw [hright]
    change v.toWord = v.toWord.take (k v) ++
      (v.toWord.drop (k v)).take (v.norm - k v - k v⁻¹) ++
      v.toWord.drop (v.norm - k v⁻¹)
    rw [List.append_assoc, show v.norm - k v⁻¹ = k v + (v.norm - k v - k v⁻¹) by omega,
      ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  refine ⟨a, m, @hmid, @hsplit, ?_⟩
  intro s t v hmem hchain
  have hv := hmem v (by simp)
  have hright := suffixProduct hU v t (fun w hw ↦ hmem w (List.mem_append_right _ hw))
    (List.isChain_append.mp hchain).2.1 (a v) (m v) (invRev (a v⁻¹)) (hsplit hv) (by
      intro w hw d
      have hw' : w ∈ t := List.mem_of_mem_head? hw
      have hp : v * w ≠ 1 :=
        (List.isChain_cons.mp (List.isChain_append.mp hchain).2.1).1 w (by simp [hw])
      rw [invRev_length, hlen]
      exact hmax (hsym (hmem w (by simp [hw']))) (hsym hv) (hswap hp) d.flip)
  let si := s.reverse.map Inv.inv
  have hsiProd : si.prod = s.prod⁻¹ := by
    simpa [si, List.map_reverse] using List.prod_reverse_noncomm (s.map Inv.inv)
  have hsiChain : (v⁻¹ :: si).IsChain (fun x y ↦ x * y ≠ 1) := by
    have hlist : v⁻¹ :: si = ((s ++ [v]).reverse).map Inv.inv := by simp [si]
    rw [hlist]
    rw [List.isChain_map, List.isChain_reverse]
    exact (show (s ++ [v]).IsChain (fun x y ↦ x * y ≠ 1) from by
      have hh : (s ++ v :: t) = (s ++ [v]) ++ t := by simp
      rw [hh] at hchain
      exact (List.isChain_append.mp hchain).1).imp (fun _ _ ↦ hswap)
  have hleftInv := suffixProduct hU v⁻¹ si (fun w hw ↦ by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hsym hv
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
      exact hsym (hmem z (List.mem_append_left _ (List.mem_reverse.mp hz))))
    hsiChain (a v⁻¹) (invRev (m v)) (invRev (a v)) (by
      rw [toWord_inv, hsplit hv, invRev_append, invRev_append, invRev_invRev,
        List.append_assoc, ← List.append_assoc (a v⁻¹)])
    (by
      intro w hw d
      have hw' : w ∈ si := List.mem_of_mem_head? hw
      have hp : v⁻¹ * w ≠ 1 :=
        (List.isChain_cons.mp hsiChain).1 w (by simp [hw])
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw'
      rw [invRev_length, hlen]
      exact hmax (hmem z (List.mem_append_left _ (List.mem_reverse.mp hz))) hv
        (by simpa only [inv_inv] using hswap hp)
        (Boundary.mk (invRev d.right) d.common (invRev d.left)
          (by simpa only [Boundary.flip, inv_inv] using d.flip.hu)
          (by simpa only [Boundary.flip, inv_inv] using d.flip.hv) d.flip.red))
  have hleft : (s.prod * FreeGroup.mk (a v ++ m v)).toWord =
      (s.prod * FreeGroup.mk (a v)).toWord ++ m v := by
    rw [hsiProd, ← invRev_append, ← inv_mk, ← inv_mk,
      ← mul_inv_rev, ← mul_inv_rev, toWord_inv, toWord_inv] at hleftInv
    simpa only [invRev_append, invRev_invRev] using congrArg invRev hleftInv
  let L := (s.prod * FreeGroup.mk (a v)).toWord
  let R := (FreeGroup.mk (invRev (a v⁻¹)) * t.prod).toWord
  have hred : IsReduced (L ++ m v ++ R) :=
    IsReduced.append_overlap (hleft ▸ isReduced_toWord) (hright ▸ isReduced_toWord) (hmid hv)
  have he : (s ++ v :: t).prod = FreeGroup.mk (L ++ m v ++ R) := by
    have hword : v = FreeGroup.mk (a v ++ m v ++ invRev (a v⁻¹)) :=
      (congrArg FreeGroup.mk (hsplit hv)).symm ▸ (mk_toWord (x := v)).symm
    simp only [List.prod_append, List.prod_cons, ← mul_mk, L, R, mk_toWord]
    conv_lhs => rw [hword]
    simp only [← mul_mk, mul_assoc]
  rw [he, toWord_mk, hred.reduce_eq]

end FreeGroup.IsNReduced

end
