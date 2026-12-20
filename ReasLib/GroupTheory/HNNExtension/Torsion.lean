/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.PNat.Basic
import Mathlib.Data.List.Chain

/-!
# Torsion in HNN extensions

Every element of finite order in an HNN extension is conjugate to an
element of the base group. The proof reduces by conjugation to a cyclically
reduced word and uses the normal form to show that a nonempty cyclically
reduced sequence of stable-letter syllables stays nontrivial under positive
powers. In particular, any exact positive order realized in the extension
is realized in the base group.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 4.
-/

public section

namespace HNNExtension

open NormalWord

variable {G : Type*} [Group G] {A B : Subgroup G} {φ : A ≃* B}

private def evalSyllables (φ : A ≃* B) (l : List (ℤˣ × G)) : HNNExtension G A B φ :=
  (l.map fun s => t ^ (s.1 : ℤ) * of s.2).prod

private theorem evalSyllables_append (l r : List (ℤˣ × G)) :
    evalSyllables φ (l ++ r) = evalSyllables φ l * evalSyllables φ r := by
  simp [evalSyllables]

private theorem evalSyllables_repeat (l : List (ℤˣ × G)) (n : ℕ) :
    evalSyllables φ (List.replicate n l).flatten = evalSyllables φ l ^ n := by
  induction n with
  | zero => simp [evalSyllables]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, evalSyllables_append, ih, pow_succ']

private theorem isConj_rotate {K : Type*} [Group K] (a b : K) : IsConj (b * a) (a * b) :=
  isConj_iff.mpr ⟨a, by simp [mul_assoc]⟩

private theorem signed_pinch {i j : ℤˣ} {g : G} (hg : g ∈ toSubgroup A B i)
    (hij : i ≠ j) :
    ∃ k : G, (t : HNNExtension G A B φ) ^ (i : ℤ) * of g * t ^ (j : ℤ) = of k := by
  rcases Int.units_eq_one_or i with rfl | rfl <;>
    rcases Int.units_eq_one_or j with rfl | rfl
  · exact (hij rfl).elim
  · lift g to A using hg
    exact ⟨φ g, by simpa using (equiv_eq_conj (φ := φ) g).symm⟩
  · lift g to B using hg
    exact ⟨φ.symm g, by simpa using (equiv_symm_eq_conj (φ := φ) g).symm⟩
  · exact (hij rfl).elim

private theorem cyclic_chain_not_torsion {l : List (ℤˣ × G)} (hne : l ≠ [])
    (hl : l.IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1))
    (hend : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, a.2 ∈ toSubgroup A B a.1 → a.1 = b.1)
    (hfin : IsOfFinOrder (evalSyllables φ l)) : False := by
  obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
  let r := (List.replicate n l).flatten
  have hr : r.IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
    apply (List.isChain_flatten (L := List.replicate n l) (by simp [List.mem_replicate, hne])).mpr
    refine ⟨?_, List.isChain_replicate_of_rel n hend⟩
    intro s hs
    have hsl : s = l := (List.mem_replicate.mp hs).2
    exact hsl ▸ hl
  let w : ReducedWord G A B := ⟨1, r, hr⟩
  have hw : w.prod φ = 1 := by
    change of (1 : G) * evalSyllables φ r = 1
    rw [map_one, one_mul, evalSyllables_repeat, hpow]
  have hempty : r = [] :=
    ReducedWord.toList_eq_nil_of_mem_of_range φ w (by rw [hw]; exact Subgroup.one_mem _)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hnil : l ++ (List.replicate n l).flatten = [] := by
    simpa only [r, List.replicate_succ, List.flatten_cons] using hempty
  exact hne (List.append_eq_nil_iff.mp hnil).1

/-- Every finite-order element of an HNN extension is conjugate to the image of an
element of the base group. The base element also has finite order by conjugacy and
injectivity of the canonical embedding. -/
theorem exists_base_isConj_of_isOfFinOrder (x : HNNExtension G A B φ) (hx : IsOfFinOrder x) :
    ∃ g : G, IsConj (of g) x := by
  classical
  obtain ⟨d⟩ := TransversalPair.nonempty G A B
  let P := fun n : ℕ => ∃ w : ReducedWord G A B, w.toList.length = n ∧ IsConj (w.prod φ) x
  have hex : ∃ n, P n := by
    let w := equiv φ d x
    have hw : w.toReducedWord.prod φ = x := (equiv φ d).symm_apply_apply x
    exact ⟨_, w.toReducedWord, rfl, hw ▸ IsConj.refl (w.toReducedWord.prod φ)⟩
  obtain ⟨w, hlen, hconj⟩ := Nat.find_spec hex
  have minimal (v : ReducedWord G A B) (hv : IsConj (v.prod φ) x) :
      w.toList.length ≤ v.toList.length :=
    hlen.symm ▸ Nat.find_min' hex (show P v.toList.length from ⟨v, rfl, hv⟩)
  cases hl : w.toList with
  | nil =>
    exact ⟨w.head, by simpa [ReducedWord.prod, hl] using hconj⟩
  | cons a tail =>
    exfalso
    by_cases htail : tail = []
    · subst tail
      let l : List (ℤˣ × G) := [(a.1, a.2 * w.head)]
      have hrot : IsConj (evalSyllables φ l) (w.prod φ) := by
        have heval : evalSyllables φ l =
            (t ^ (a.1 : ℤ) * of a.2) * of w.head := by
          simp [l, evalSyllables, map_mul, mul_assoc]
        rw [heval]
        change IsConj _ (of w.head * evalSyllables φ w.toList)
        rw [hl]
        simpa only [evalSyllables, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one] using isConj_rotate (of w.head : HNNExtension G A B φ)
            (t ^ (a.1 : ℤ) * of a.2)
      exact cyclic_chain_not_torsion (l := l) (by simp [l]) (by simp [l])
        (by simp [l]) ((hrot.trans hconj).symm.isOfFinOrder hx)
    · obtain ⟨b, m, hm⟩ : ∃ b m, tail = m ++ [b] :=
        ⟨tail.getLast htail, tail.dropLast, (List.dropLast_append_getLast htail).symm⟩
      have hwlist : w.toList = (a :: m) ++ [b] := by simpa [hm] using hl
      let R := fun c e : ℤˣ × G => c.2 ∈ toSubgroup A B c.1 → c.1 = e.1
      have hchain : ((a :: m) ++ [b]).IsChain R := hwlist ▸ w.chain
      -- Move the head coefficient to the last syllable. Only the new boundary can pinch.
      let b' : ℤˣ × G := (b.1, b.2 * w.head)
      have hboundary : R b' a := by
        intro hg
        by_contra hab
        obtain ⟨k, hk⟩ := signed_pinch (φ := φ) hg hab
        let v : ReducedWord G A B := ⟨k * a.2, m, hchain.left_of_append.tail⟩
        let firstFactor : HNNExtension G A B φ := of w.head * (t ^ (a.1 : ℤ) * of a.2)
        let lastFactor : HNNExtension G A B φ := evalSyllables φ m * (t ^ (b.1 : ℤ) * of b.2)
        have hwprod : w.prod φ = firstFactor * lastFactor := by
          simp [ReducedWord.prod, hwlist, firstFactor, lastFactor, evalSyllables, mul_assoc]
        have hvprod : v.prod φ = (of (k * a.2) : HNNExtension G A B φ) * evalSyllables φ m := rfl
        have hshort : lastFactor * firstFactor = evalSyllables φ m * of (k * a.2) := by
          have hcollapse :
              (t : HNNExtension G A B φ) ^ (b.1 : ℤ) * of b.2 * of w.head *
                t ^ (a.1 : ℤ) = of k := by
            simpa [b', map_mul, mul_assoc] using hk
          calc
            lastFactor * firstFactor =
                evalSyllables φ m *
                  (((t ^ (b.1 : ℤ) * of b.2) * of w.head * t ^ (a.1 : ℤ)) * of a.2) := by
              simp [lastFactor, firstFactor, mul_assoc]
            _ = _ := by rw [hcollapse, map_mul]
        have hvconj : IsConj (v.prod φ) (w.prod φ) := by
          rw [hvprod, hwprod]
          have hrotate : IsConj (of (k * a.2) * evalSyllables φ m)
              (lastFactor * firstFactor) := by
            rw [hshort]
            exact (isConj_rotate (of (k * a.2)) (evalSyllables φ m)).symm
          exact hrotate.trans (isConj_rotate firstFactor lastFactor)
        have hmin := minimal v (hvconj.trans hconj)
        simp [v, hwlist] at hmin
      let l := (a :: m) ++ [b']
      have hcyclic : l.IsChain R := by
        apply hchain.left_of_append.append (List.IsChain.singleton b')
        intro c hc e he
        have heq : b' = e := by simpa using he
        subst e
        exact (List.isChain_append.mp hchain).2.2 c hc b (by simp)
      have hend : ∀ c ∈ l.getLast?, ∀ e ∈ l.head?, R c e := by
        have hlast : l.getLast? = some b' := List.getLast?_concat
        have hfirst : l.head? = some a := rfl
        simpa only [hlast, hfirst, Option.mem_some_iff, forall_eq'] using hboundary
      have hrot : IsConj (evalSyllables φ l) (w.prod φ) := by
        have heval : evalSyllables φ l = evalSyllables φ w.toList * of w.head := by
          simp [l, b', hwlist, evalSyllables, map_mul, mul_assoc]
        rw [heval]
        exact isConj_rotate (of w.head : HNNExtension G A B φ) (evalSyllables φ w.toList)
      exact cyclic_chain_not_torsion (l := l) (by simp [l]) hcyclic hend
        ((hrot.trans hconj).symm.isOfFinOrder hx)

/-- If an HNN extension contains an element of exact positive order `n`, then the
base group contains an element of exact order `n`. -/
theorem exists_base_orderOf_eq (n : ℕ+)
    (hx : ∃ x : HNNExtension G A B φ, orderOf x = n) :
    ∃ g : G, orderOf g = n := by
  rcases hx with ⟨x, hx⟩
  have hfin : IsOfFinOrder x := by
    rw [← orderOf_pos_iff, hx]
    exact n.pos
  obtain ⟨g, hconj⟩ := exists_base_isConj_of_isOfFinOrder x hfin
  refine ⟨g, ?_⟩
  calc
    orderOf g = orderOf (of g : HNNExtension G A B φ) :=
      (orderOf_injective of (of_injective φ) g).symm
    _ = orderOf x := by
      rcases hconj with ⟨c, hc⟩
      simpa using SemiconjBy.orderOf_eq (↑c) hc
    _ = n := hx

end HNNExtension
