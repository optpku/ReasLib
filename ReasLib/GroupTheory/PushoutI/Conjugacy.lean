/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.GroupTheory.PushoutI.TwoFactor
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.List.Rotate

/-!
# Conjugacy in free products with amalgamation

A cyclically reduced word with at least two syllables starts and ends in
different factors. Weak cyclic reducedness allows the same factor at both
ends of a longer word when the product of the last and first syllables lies
outside the amalgamated subgroup.

If two cyclically reduced words represent conjugate elements in a two-factor
amalgamated product and the first has at least two syllables, the second
represents a cyclic rotation of the first conjugated by an element of the
amalgamated subgroup.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory* (1977), Chapter 4.
-/

universe u

set_option autoImplicit false

open List Monoid Monoid.CoprodI

namespace Monoid.CoprodI.Word

variable {A G H : Type u} [Group A] [Group G] [Group H]

/-- A reduced word in a two-factor amalgamated product is cyclically reduced if
its first and last syllables lie in different factors whenever it has at least two
syllables. Reducedness allows any word with at most one syllable. -/
@[expose] public def IsCyclicallyReduced (φG : A →* G) (φH : A →* H)
    (w : Word (twoFactorFamily G H)) : Prop :=
  Monoid.PushoutI.TwoFactorReduced φG φH w ∧
    ∀ {x y : Σ b, twoFactorFamily G H b}
      (_hx : w.toList.head? = some x)
      (_hy : w.toList.getLast? = some y)
      (_hxy : x.1 = y.1),
        w.toList.length ≤ 1

/-- The first and last syllables of a cyclically reduced word of length at least two
belong to different factors. -/
public theorem firstFactor_ne_lastFactor_of_isCyclicallyReduced
    (φG : A →* G) (φH : A →* H) {w : Word (twoFactorFamily G H)}
    (hw : w.IsCyclicallyReduced φG φH) (hwlen : 2 ≤ w.toList.length)
    {x y : Σ b, twoFactorFamily G H b}
    (hx : w.toList.head? = some x) (hy : w.toList.getLast? = some y) :
    x.1 ≠ y.1 := by
  intro hxy
  have hlen : w.toList.length ≤ 1 := hw.2 hx hy hxy
  omega

end Monoid.CoprodI.Word

namespace Monoid.PushoutI

section

variable {C : Type u} {F : Bool → Type u} [Group C] [∀ i, Group (F i)]
variable {φ : ∀ i, C →* F i}

private abbrev Syllable (F : Bool → Type u) := Σ i, F i

private def alternating (l : List (Syllable F)) : Prop :=
  l.IsChain fun x y => x.1 ≠ y.1

private def exterior (φ : ∀ i, C →* F i) (l : List (Syllable F)) : Prop :=
  ∀ x ∈ l, x.2 ∉ (φ x.1).range

private def eval (φ : ∀ i, C →* F i) (l : List (Syllable F)) : PushoutI φ :=
  (l.map fun x => of x.1 x.2).prod

private def invSyllable (x : Syllable F) : Syllable F := ⟨x.1, x.2⁻¹⟩

private def invReverse (l : List (Syllable F)) : List (Syllable F) :=
  l.reverse.map invSyllable

private theorem eval_append (l r : List (Syllable F)) :
    eval φ (l ++ r) = eval φ l * eval φ r := by
  simp [eval]

private theorem eval_cons (x : Syllable F) (l : List (Syllable F)) :
    eval φ (x :: l) = of x.1 x.2 * eval φ l := rfl

private theorem eval_nil : eval φ [] = 1 := rfl

private theorem eval_ofWord (w : Word F) : eval φ w.toList = ofCoprodI w.prod := by
  simp [eval, Word.prod, MonoidHom.map_list_prod, Function.comp_def, ofCoprodI_of]

private theorem eval_invReverse (l : List (Syllable F)) :
    eval φ (invReverse l) = (eval φ l)⁻¹ := by
  induction l with
  | nil => simp [eval, invReverse]
  | cons x l ih =>
    rw [show invReverse (x :: l) = invReverse l ++ [invSyllable x] by simp [invReverse]]
    rw [eval_append, ih]
    simp [eval, invSyllable, mul_inv_rev]

private theorem invReverse_invReverse (l : List (Syllable F)) :
    invReverse (invReverse l) = l := by
  rw [invReverse, invReverse, ← List.map_reverse, List.reverse_reverse, List.map_map]
  have h : invSyllable ∘ invSyllable = (id : Syllable F → Syllable F) := by
    funext x
    rcases x with ⟨i, g⟩
    exact congrArg (Sigma.mk i) (inv_inv g)
  rw [h, List.map_id]

private theorem indices_invReverse (l : List (Syllable F)) :
    (invReverse l).map Sigma.fst = (l.map Sigma.fst).reverse := by
  simp [invReverse, List.map_map, Function.comp_def, invSyllable, List.map_reverse]

private theorem alternating_invReverse {l : List (Syllable F)} (h : alternating l) :
    alternating (invReverse l) := by
  rw [alternating, invReverse, List.isChain_map, List.isChain_reverse]
  exact h.imp fun _ _ hne => Ne.symm hne

private theorem exterior_invReverse {l : List (Syllable F)} (h : exterior φ l) :
    exterior φ (invReverse l) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  intro hin
  apply h y (List.mem_reverse.mp hy)
  simpa [invSyllable] using (φ y.1).range.inv_mem hin

private def wordOf (l : List (Syllable F)) (ha : alternating l)
    (he : exterior φ l) : Word F :=
  ⟨l, fun x hx hx1 => he x hx (by rw [hx1]; exact (φ x.1).range.one_mem), ha⟩

private theorem eval_eq_indices (d : NormalWord.Transversal φ) {l r : List (Syllable F)}
    (hl : alternating l) (hle : exterior φ l) (hr : alternating r) (hre : exterior φ r)
    (heq : eval φ l = eval φ r) : l.map Sigma.fst = r.map Sigma.fst := by
  obtain ⟨ln, hln, hli⟩ := Reduced.exists_normalWord_prod_eq d
    (w := wordOf l hl hle) hle
  obtain ⟨rn, hrn, hri⟩ := Reduced.exists_normalWord_prod_eq d
    (w := wordOf r hr hre) hre
  rw [← eval_ofWord] at hln hrn
  have he : ln = rn := NormalWord.prod_injective (hln.trans (heq.trans hrn.symm))
  exact hli.symm.trans (he ▸ hri)

private theorem exterior_append {l r : List (Syllable F)}
    (hl : exterior φ l) (hr : exterior φ r) : exterior φ (l ++ r) :=
  fun x hx => (List.mem_append.mp hx).elim (hl x) (hr x)

private theorem exterior_tail {x : Syllable F} {l : List (Syllable F)}
    (h : exterior φ (x :: l)) : exterior φ l :=
  fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem mul_left_outside (i : Bool) (b : C) {g : F i}
    (hg : g ∉ (φ i).range) : φ i b * g ∉ (φ i).range := by
  intro h
  have hh := (φ i).range.mul_mem ((φ i).range.inv_mem (⟨b, rfl⟩ : φ i b ∈ (φ i).range)) h
  exact hg (by simpa using hh)

private theorem absorb_cons (b : C) (x : Syllable F) (l : List (Syllable F))
    (ha : alternating (x :: l)) (he : exterior φ (x :: l)) :
    ∃ l' : List (Syllable F), alternating l' ∧ exterior φ l' ∧
      l'.map Sigma.fst = (x :: l).map Sigma.fst ∧
      eval φ l' = base φ b * eval φ (x :: l) := by
  refine ⟨⟨x.1, φ x.1 b * x.2⟩ :: l, ?_, ?_, rfl, ?_⟩
  · simpa only [alternating, List.isChain_cons] using ha
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact mul_left_outside x.1 b (he x List.mem_cons_self)
    · exact he y (List.mem_cons_of_mem x hy)
  · simp only [eval_cons, map_mul, of_apply_eq_base, mul_assoc]

private theorem absorb_nonempty (b : C) {l : List (Syllable F)} (hn : l ≠ [])
    (ha : alternating l) (he : exterior φ l) :
    ∃ l' : List (Syllable F), alternating l' ∧ exterior φ l' ∧
      l'.map Sigma.fst = l.map Sigma.fst ∧ eval φ l' = base φ b * eval φ l := by
  cases l with
  | nil => contradiction
  | cons x l => exact absorb_cons b x l ha he

private theorem absorb_conj (b : C) {l : List (Syllable F)} (hn : l ≠ [])
    (ha : alternating l) (he : exterior φ l) :
    ∃ l' : List (Syllable F), alternating l' ∧ exterior φ l' ∧
      l'.map Sigma.fst = l.map Sigma.fst ∧
      eval φ l' = (base φ b)⁻¹ * eval φ l * base φ b := by
  obtain ⟨r, hra, hre, hri, hr⟩ := absorb_nonempty b⁻¹ hn ha he
  have hrn : invReverse r ≠ [] := by
    intro h
    have hi := congrArg (List.map Sigma.fst) h
    rw [indices_invReverse, hri] at hi
    exact hn (by simpa using hi)
  obtain ⟨s, hsa, hse, hsi, hs⟩ := absorb_nonempty b⁻¹ hrn
    (alternating_invReverse hra) (exterior_invReverse hre)
  refine ⟨invReverse s, alternating_invReverse hsa, exterior_invReverse hse, ?_, ?_⟩
  · rw [indices_invReverse, hsi, indices_invReverse, List.reverse_reverse, hri]
  · rw [eval_invReverse, hs, eval_invReverse, hr]
    simp [mul_inv_rev, mul_assoc]

private def sameEnds (l : List Bool) : Prop := l.head? = l.getLast?

private def cyclicOutside (φ : ∀ i, C →* F i) (l : List (Syllable F)) : Prop :=
  alternating l ∧ exterior φ l ∧ 2 ≤ l.length ∧ ¬ sameEnds (l.map Sigma.fst)

private theorem sameEnds_reverse (l : List Bool) : sameEnds l.reverse ↔ sameEnds l := by
  simp [sameEnds, eq_comm]

private theorem cyclicOutside_invReverse {l : List (Syllable F)} (h : cyclicOutside φ l) :
    cyclicOutside φ (invReverse l) :=
  ⟨alternating_invReverse h.1, exterior_invReverse h.2.1,
    by simpa [invReverse] using h.2.2.1,
    by
      rw [indices_invReverse, sameEnds_reverse]
      exact h.2.2.2⟩

private def excludesSameEnds (φ : ∀ i, C →* F i) (z : PushoutI φ) : Prop :=
  ∀ l : List (Syllable F), alternating l → exterior φ l → 2 ≤ l.length →
    sameEnds (l.map Sigma.fst) → eval φ l ≠ z

private theorem excludesSameEnds_inv {z : PushoutI φ} (h : excludesSameEnds φ z) :
    excludesSameEnds φ z⁻¹ := by
  intro l ha he hl hb heq
  apply h (invReverse l) (alternating_invReverse ha) (exterior_invReverse he)
  · simpa [invReverse] using hl
  · simpa [indices_invReverse, sameEnds_reverse] using hb
  · rw [eval_invReverse, heq, inv_inv]

private theorem eval_ne_base (d : NormalWord.Transversal φ) {l : List (Syllable F)}
    (ha : alternating l) (he : exterior φ l) (hn : l ≠ []) (b : C) :
    eval φ l ≠ base φ b := by
  intro h
  have hempty := Reduced.eq_empty_of_mem_range d.injective
    (w := wordOf l ha he) he ⟨b, h.symm.trans (eval_ofWord (wordOf l ha he))⟩
  exact hn (congrArg Word.toList hempty)

omit [∀ i, Group (F i)] in
private theorem cyclic_endpoints {l : List (Syllable F)} (hn : l ≠ [])
    (h : ∀ {x y : Syllable F}, l.head? = some x → l.getLast? = some y → x.1 ≠ y.1) :
    ¬ sameEnds (l.map Sigma.fst) := by
  intro he
  apply h (List.head?_eq_some_head hn) (List.getLast?_eq_some_getLast hn)
  simpa [sameEnds, List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn] using he

private theorem excludesSameEnds_of_word (d : NormalWord.Transversal φ) (v : Word F)
    (hv : v.toList.length ≤ 1 ∨ Reduced φ v)
    (hb : ∀ {x y : Syllable F}, v.toList.head? = some x → v.toList.getLast? = some y →
      x.1 = y.1 → v.toList.length ≤ 1) : excludesSameEnds φ (eval φ v.toList) := by
  intro l ha he hl hs heq
  by_cases hr : Reduced φ v
  · have hi := eval_eq_indices d ha he v.chain_ne hr heq
    have hlen := congrArg List.length hi
    simp only [List.length_map] at hlen
    have hvlen : 2 ≤ v.toList.length := hlen ▸ hl
    have hn : v.toList ≠ [] := by
      intro hn
      simp [hn] at hvlen
    apply cyclic_endpoints hn (fun hx hy hxy => by have := hb hx hy hxy; omega)
    rwa [← hi]
  · -- A source-reduced word with a base syllable must be a singleton.
    unfold Reduced at hr
    push Not at hr
    obtain ⟨x, hx, hmem⟩ := hr
    obtain ⟨b, hb'⟩ := hmem
    have hshort := hv.resolve_right (by
      intro h
      exact h x hx ⟨b, hb'⟩)
    have hlist : v.toList = [x] := by
      have hlen : v.toList.length = 1 := by
        have := List.length_pos_of_mem hx
        omega
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen
      have hxy : x = y := List.mem_singleton.mp (hy ▸ hx)
      exact hy.trans (congrArg (fun z => [z]) hxy.symm)
    have hbase : eval φ v.toList = base φ b := by
      rw [hlist, eval_cons, ← hb', of_apply_eq_base, eval_nil, mul_one]
    exact eval_ne_base d ha he (by intro hn; simp [hn] at hl) b (heq.trans hbase)

omit [∀ i, Group (F i)] in
private theorem alternating_iff_indices (l : List (Syllable F)) :
    alternating l ↔ (l.map Sigma.fst).IsChain (· ≠ ·) :=
  (List.isChain_map Sigma.fst).symm

private theorem sandwich_indices (i : Bool) (t m : List Bool)
    (ht : (i :: t).IsChain (· ≠ ·)) (hm : m.IsChain (· ≠ ·))
    (hf : m.head? = some i) (hl : m.getLast? = some i) :
    (t.reverse ++ (m ++ t)).IsChain (· ≠ ·) ∧ sameEnds (t.reverse ++ (m ++ t)) := by
  have ht' := List.isChain_cons.mp ht
  have hright : (m ++ t).IsChain (· ≠ ·) := hm.append ht'.2 (by
    intro x hx y hy
    have hxi : i = x := by simpa [hl] using hx
    subst x
    exact ht'.1 y hy)
  refine ⟨(List.isChain_reverse.mpr (ht'.2.imp fun _ _ h => Ne.symm h)).append hright ?_, ?_⟩
  · intro x hx y hy
    have hyi : i = y := by simpa [hf] using hy
    subst y
    exact (ht'.1 x (by simpa using hx)).symm
  · cases t with
    | nil => simp [sameEnds, hf, hl]
    | cons x t =>
      unfold sameEnds
      rw [List.head?_append_of_ne_nil _ (by simp), List.head?_reverse,
        List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_append_of_ne_nil _ (by simp)]

private theorem shorten_base (b a : C) (t : List (Syllable F))
    (ha : alternating t) (he : exterior φ t) :
    ∃ t' : List (Syllable F), ∃ a' : C, alternating t' ∧ exterior φ t' ∧
      t'.length = t.length ∧
      eval φ t' * base φ a' = base φ b * (eval φ t * base φ a) := by
  cases t with
  | nil => exact ⟨[], b * a, ha, he, rfl, by simp [eval]⟩
  | cons x t =>
    obtain ⟨r, hra, hre, hri, hr⟩ := absorb_cons b x t ha he
    exact ⟨r, a, hra, hre, by simpa using congrArg List.length hri, by rw [hr, mul_assoc]⟩

private theorem shorten_left {z : PushoutI φ}
    (hz : excludesSameEnds φ z) (i : Bool) (g k : F i)
    (xs t : List (Syllable F)) (a : C)
    (hx : cyclicOutside φ (⟨i, g⟩ :: xs))
    (ht : alternating (⟨i, k⟩ :: t)) (hte : exterior φ (⟨i, k⟩ :: t))
    (h : z = (eval φ (⟨i, k⟩ :: t) * base φ a)⁻¹ *
      eval φ (⟨i, g⟩ :: xs) * (eval φ (⟨i, k⟩ :: t) * base φ a)) :
    ∃ r t' : List (Syllable F), ∃ a' : C, (⟨i, g⟩ :: xs) ~r r ∧
      cyclicOutside φ r ∧ alternating t' ∧ exterior φ t' ∧ t'.length = t.length ∧
      z = (eval φ t' * base φ a')⁻¹ * eval φ r * (eval φ t' * base φ a') := by
  have hxs : xs ≠ [] := by
    intro hnil
    have := hx.2.2.1
    simp [hnil] at this
  have hxi := (List.isChain_cons.mp ((alternating_iff_indices _).mp hx.1))
  have hfix : ∀ y ∈ (xs.map Sigma.fst).head?, i ≠ y := hxi.1
  have hlast : (xs.map Sigma.fst).getLast? ≠ some i := by
    intro heq
    apply hx.2.2.2
    simp [sameEnds, List.getLast?_cons_of_ne_nil (by simpa using hxs :
      xs.map Sigma.fst ≠ []), heq]
  have hx_append (v : F i) : alternating (xs ++ [⟨i, v⟩]) := by
    apply (alternating_iff_indices _).mpr
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact hxi.2.append (List.isChain_singleton i) (by
      intro x hx' y hy
      have hyi : i = y := by simpa using hy
      subst y
      intro hxi'
      subst x
      exact hlast (by simpa using hx'))
  by_cases hmem : k⁻¹ * g ∈ (φ i).range
  · -- Move the first syllable to the end and absorb the base syllable into the conjugator.
    obtain ⟨b, hb⟩ := hmem
    obtain ⟨r, a', hra, hre, hrl, hr⟩ := shorten_base b⁻¹ a t
      (by exact (List.isChain_cons.mp ht).2) (exterior_tail hte)
    refine ⟨xs ++ [⟨i, g⟩], r, a', List.IsRotated.cons_append_singleton,
      ⟨hx_append g, exterior_append (exterior_tail hx.2.1) ?_, ?_, ?_⟩,
      hra, hre, hrl, ?_⟩
    · intro x hx'
      have heq : x = ⟨i, g⟩ := List.mem_singleton.mp hx'
      subst x
      exact hx.2.1 _ List.mem_cons_self
    · simpa [Nat.add_comm] using hx.2.2.1
    · intro heq
      simp only [sameEnds, List.map_append, List.map_cons, List.map_nil, List.getLast?_append,
        List.getLast?_singleton, Option.some_or, List.head?_append] at heq
      have hhh : (xs.map Sigma.fst).head? ≠ none := by simpa using hxs
      cases hhd : (xs.map Sigma.fst).head? with
      | none => exact hhh hhd
      | some j =>
        simp [hhd] at heq
        exact hfix i (by simpa [heq] using hhd) rfl
    · have hbk : (of (φ := φ) i k)⁻¹ * of i g = base φ b := by
        rw [← map_inv, ← map_mul, ← hb, of_apply_eq_base]
      have hk : of (φ := φ) i k = of i g * (base φ b)⁻¹ := by
        rw [← hbk, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hr, h, eval_cons, eval_cons, eval_append]
      simp only [eval, List.map_singleton, List.prod_singleton, map_inv] at hk ⊢
      rw [hk]
      simp [mul_inv_rev, mul_assoc]
  · -- The merged boundary syllable survives. The conjugator tail then extends both
    -- ends to an alternating word whose endpoint factors agree.
    let m : List (Syllable F) := ⟨i, k⁻¹ * g⟩ :: (xs ++ [⟨i, k⟩])
    let l := invReverse t ++ (m ++ t)
    have hmi : m.map Sigma.fst = i :: (xs.map Sigma.fst ++ [i]) := by simp [m]
    have hma : alternating m := by
      apply (alternating_iff_indices _).mpr
      rw [hmi]
      have hc : (xs.map Sigma.fst ++ [i]).IsChain (· ≠ ·) := by
        simpa only [List.map_append, List.map_singleton] using
          (alternating_iff_indices _).mp (hx_append k)
      apply hc.cons
      rw [List.head?_append_of_ne_nil _ (by simpa using hxs)]
      exact hfix
    have hme : exterior φ m := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hmem
      · rcases List.mem_append.mp hy with hy | hy
        · exact exterior_tail hx.2.1 y hy
        · have hyk := List.mem_singleton.mp hy
          subst y
          exact hte _ List.mem_cons_self
    have ht' := (alternating_iff_indices _).mp ht
    have hs := sandwich_indices i (t.map Sigma.fst) (m.map Sigma.fst) ht'
      ((alternating_iff_indices _).mp hma) (by simp [hmi])
      (by simp [hmi, List.getLast?_cons_of_ne_nil])
    have hli : l.map Sigma.fst = (t.map Sigma.fst).reverse ++ (m.map Sigma.fst ++ t.map Sigma.fst) := by
      simp [l, indices_invReverse]
    have hl : 2 ≤ l.length := by
      simp [l, m, invReverse]
      omega
    have hle : exterior φ l :=
      exterior_append (exterior_invReverse (exterior_tail hte))
        (exterior_append hme (exterior_tail hte))
    have hla : alternating l := (alternating_iff_indices l).mpr (hli.symm ▸ hs.1)
    obtain ⟨r, hra, hre, hri, hr⟩ := absorb_conj a
      (by intro hn; simp [hn] at hl) hla hle
    exfalso
    refine hz r hra hre ?_ (hri.symm ▸ hli.symm ▸ hs.2) ?_
    · have hi := congrArg List.length hri
      simp only [List.length_map] at hi
      omega
    · rw [hr, h]
      simp only [l, m, eval_append, eval_cons, eval_invReverse, eval_nil, mul_one,
        map_mul, map_inv, mul_inv_rev, mul_assoc]

private theorem shorten {z : PushoutI φ}
    (hz : excludesSameEnds φ z) {l : List (Syllable F)} (k : Syllable F)
    (t : List (Syllable F)) (a : C) (hl : cyclicOutside φ l)
    (ht : alternating (k :: t)) (he : exterior φ (k :: t))
    (h : z = (eval φ (k :: t) * base φ a)⁻¹ * eval φ l * (eval φ (k :: t) * base φ a)) :
    ∃ r t' : List (Syllable F), ∃ a' : C, l ~r r ∧ cyclicOutside φ r ∧
      alternating t' ∧ exterior φ t' ∧ t'.length = t.length ∧
      z = (eval φ t' * base φ a')⁻¹ * eval φ r * (eval φ t' * base φ a') := by
  cases l with
  | nil => have := hl.2.2.1; simp at this
  | cons x xs =>
    obtain ⟨i, g⟩ := x
    obtain ⟨j, b⟩ := k
    by_cases hij : i = j
    · subst j
      exact shorten_left hz i g b xs t a hl ht he h
    · -- Inverting the word exchanges its endpoint factors and leaves the conjugator in place.
      have hcinv := cyclicOutside_invReverse hl
      have hlen := hcinv.2.2.1
      cases hr : invReverse (⟨i, g⟩ :: xs) with
      | nil => simp [hr] at hlen
      | cons y ys =>
        obtain ⟨k, c⟩ := y
        have hki : k ≠ i := by
          intro hki
          have hm := congrArg (List.head? ∘ List.map Sigma.fst) hr
          simp only [Function.comp_apply, indices_invReverse, List.head?_reverse,
            List.map_cons, List.head?_cons, hki] at hm
          exact hl.2.2.2 (by simpa [sameEnds] using hm.symm)
        have hkj : k = j := by cases i <;> cases j <;> cases k <;> simp_all
        subst k
        have h' : z⁻¹ = (eval φ (⟨j, b⟩ :: t) * base φ a)⁻¹ *
            eval φ (⟨j, c⟩ :: ys) * (eval φ (⟨j, b⟩ :: t) * base φ a) := by
          rw [← hr, eval_invReverse, h]
          simp [mul_inv_rev, mul_assoc]
        obtain ⟨r, t', a', hrot, hcyc, hta, hte, htl, hnew⟩ :=
          shorten_left (excludesSameEnds_inv hz) j c b ys t a (hr ▸ hcinv) ht he h'
        rw [← hr] at hrot
        have hrot' : invReverse (invReverse (⟨i, g⟩ :: xs)) ~r invReverse r :=
          hrot.reverse.map invSyllable
        rw [invReverse_invReverse] at hrot'
        refine ⟨invReverse r, t', a', hrot', cyclicOutside_invReverse hcyc, hta, hte, htl, ?_⟩
        rw [eval_invReverse, ← inv_inj] at ⊢
        simpa [mul_inv_rev, mul_assoc] using hnew

private theorem conjugacy_rotation {z : PushoutI φ}
    (hz : excludesSameEnds φ z) (n : ℕ) {t l : List (Syllable F)} {a : C}
    (htlen : t.length = n) (ht : alternating t) (hte : exterior φ t)
    (hl : cyclicOutside φ l)
    (h : z = (eval φ t * base φ a)⁻¹ * eval φ l * (eval φ t * base φ a)) :
    ∃ b : C, ∃ r : List (Syllable F), l ~r r ∧ cyclicOutside φ r ∧
      z = (base φ b)⁻¹ * eval φ r * base φ b := by
  induction n generalizing t l a with
  | zero =>
    have ht0 := List.length_eq_zero_iff.mp htlen
    exact ⟨a, l, List.IsRotated.refl l, hl, by simpa [ht0, eval] using h⟩
  | succ n ih =>
    cases t with
    | nil => simp at htlen
    | cons x t =>
      obtain ⟨r, t', a', hrot, hrc, hta, hte', htl, heq⟩ := shorten hz x t a hl ht hte h
      have hlen : t'.length = n := htl.trans (Nat.succ.inj htlen)
      obtain ⟨b, s, hrs, hsc, hsv⟩ := ih hlen hta hte' hrc heq
      exact ⟨b, s, hrot.trans hrs, hsc, hsv⟩

private theorem conjugator_normalForm (d : NormalWord.Transversal φ) (c : PushoutI φ) :
    ∃ t : List (Syllable F), ∃ a : C, alternating t ∧ exterior φ t ∧
      c = eval φ t * base φ a := by
  classical
  let w : NormalWord d := NormalWord.equiv c⁻¹
  have hw : w.prod = c⁻¹ := (NormalWord.equiv (d := d)).symm_apply_apply _
  have he : exterior φ w.toList := by
    intro x hx hbase
    have hset := w.normalized x.1 x.2 hx
    have hcoe := (d.compl x.1).coe_equiv_snd_eq_one_iff_mem (d.one_mem x.1) |>.mpr hbase
    have hrep := (d.compl x.1).equiv_snd_eq_self_iff_mem (φ x.1).range.one_mem |>.mpr hset
    exact w.ne_one x hx (hrep.symm.trans hcoe)
  refine ⟨invReverse w.toList, w.head⁻¹, alternating_invReverse w.chain_ne,
    exterior_invReverse he, ?_⟩
  rw [eval_invReverse, eval_ofWord, map_inv, ← mul_inv_rev, ← NormalWord.prod, hw, inv_inv]

private theorem exists_rotation_of_isConj (φ : ∀ i, C →* F i)
    (hφ : ∀ i, Function.Injective (φ i)) {u v : Word F}
    (hu : Reduced φ u) (hu_len : 2 ≤ u.toList.length)
    (hu_end : ∀ {x y : Syllable F}, u.toList.head? = some x → u.toList.getLast? = some y →
      x.1 ≠ y.1)
    (hv : v.toList.length ≤ 1 ∨ Reduced φ v)
    (hv_end : ∀ {x y : Syllable F}, v.toList.head? = some x → v.toList.getLast? = some y →
      x.1 = y.1 → v.toList.length ≤ 1)
    (hconj : IsConj (ofCoprodI (φ := φ) u.prod) (ofCoprodI v.prod)) :
    ∃ a : C, ∃ w : Word F, u.toList ~r w.toList ∧
      ofCoprodI v.prod = (base φ a)⁻¹ * ofCoprodI w.prod * base φ a := by
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ hφ
  have hz := excludesSameEnds_of_word d v hv hv_end
  have hcyc : cyclicOutside φ u.toList :=
    ⟨u.chain_ne, hu, hu_len, cyclic_endpoints (by intro h; simp [h] at hu_len) hu_end⟩
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  obtain ⟨t, a, ht, hte, hnormal⟩ := conjugator_normalForm d c⁻¹
  have heq : eval φ v.toList =
      (eval φ t * base φ a)⁻¹ * eval φ u.toList * (eval φ t * base φ a) := by
    rw [← hnormal, eval_ofWord, eval_ofWord, inv_inv, hc]
  obtain ⟨b, r, hrot, hrc, h⟩ := conjugacy_rotation hz t.length rfl ht hte hcyc heq
  let w := wordOf r hrc.1 hrc.2.1
  refine ⟨b, w, hrot, ?_⟩
  rw [← eval_ofWord, ← eval_ofWord]
  exact h

end

end Monoid.PushoutI

namespace Subgroup.amalgamatedProductAlong

variable {G H : Type u} [Group G] [Group H]
variable {A : Subgroup G} {B : Subgroup H}

/-- A reduced word of syllable length at most one is cyclically reduced in the free product
with amalgamation along `e`. -/
public theorem isCyclicallyReduced_of_length_le_one
    (e : A ≃* B) {w : Word (twoFactorFamily G H)}
    (hwred : Reduced e w) (hw : w.toList.length ≤ 1) :
    w.IsCyclicallyReduced A.subtype (B.subtype.comp e.toMonoidHom) := by
  exact ⟨hwred, fun _ _ _ ↦ hw⟩

/-- A word is weakly cyclically reduced in the free product with amalgamation along `e` if it
is reduced and a boundary pinch through the amalgamated subgroup can occur only in syllable
length at most one. For a longer word whose last and first syllables lie in the same factor,
the product of the last syllable followed by the first must lie outside the image of the
amalgamated subgroup in the pushout. -/
@[expose] public def IsWeaklyCyclicallyReduced
    (e : A ≃* B) (w : Word (twoFactorFamily G H)) : Prop :=
  Reduced e w ∧
    ∀ {b} {yLast yFirst : twoFactorFamily G H b},
      w.toList.getLast? = some ⟨b, yLast⟩ →
        w.toList.head? = some ⟨b, yFirst⟩ →
          ((Monoid.PushoutI.of b yLast : Subgroup.amalgamatedProductAlong e) *
            Monoid.PushoutI.of b yFirst) ∈ (Subgroup.amalgamatedProductAlong.base e).range →
            w.toList.length ≤ 1

/-- A reduced word of syllable length at most one is weakly cyclically reduced in the free
product with amalgamation along `e`. -/
public theorem isWeaklyCyclicallyReduced_of_length_le_one
    (e : A ≃* B) {w : Word (twoFactorFamily G H)}
    (hwred : Reduced e w) (hw : w.toList.length ≤ 1) :
    IsWeaklyCyclicallyReduced e w := by
  refine ⟨hwred, ?_⟩
  intro _ _ _ _ _ _
  exact hw

/-- If two cyclically reduced words are conjugate in the free product amalgamated along `e`
and the first has at least two syllables, the second evaluates to a cyclic rotation of the
first word's syllables conjugated by an element of the amalgamated subgroup `A`. -/
public theorem exists_isRotated_and_eq_base_conj_of_isConj
    (e : A ≃* B) {u v : Word (twoFactorFamily G H)}
    (hu : u.IsCyclicallyReduced A.subtype (B.subtype.comp e.toMonoidHom))
    (hu_len : 2 ≤ u.toList.length)
    (hv : v.IsCyclicallyReduced A.subtype (B.subtype.comp e.toMonoidHom))
    (hconj : IsConj (ofWord e u) (ofWord e v)) :
    ∃ a : A, ∃ w : Word (twoFactorFamily G H),
      u.toList ~r w.toList ∧ ofWord e v = (base e a)⁻¹ * ofWord e w * base e a := by
  apply Monoid.PushoutI.exists_rotation_of_isConj
    (twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom)) _ _
    hu_len (Word.firstFactor_ne_lastFactor_of_isCyclicallyReduced _ _ hu hu_len) hv.1 hv.2 hconj
  · intro i
    cases i
    · exact (MulEquiv.ulift.symm : G ≃* twoFactorFamily G H false).injective.comp
        Subtype.coe_injective
    · exact (MulEquiv.ulift.symm : H ≃* twoFactorFamily G H true).injective.comp
        (Subtype.coe_injective.comp e.injective)
  · exact (reduced_iff_of_one_lt_length e (by omega)).mp hu.1

end Subgroup.amalgamatedProductAlong
