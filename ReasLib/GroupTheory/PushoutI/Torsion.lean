/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.GroupTheory.PushoutI.TwoFactor
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Torsion in amalgamated free products

In the amalgamated free product of a nonempty family of groups along
injective maps, every finite-order element is conjugate to the image of a
finite-order element of a factor. The proof chooses a shortest word among
representatives of the conjugacy class and shows that, if it has more than
one letter, repeating it produces a nonempty reduced word. The module
also specializes the result to the amalgamated free product of two groups.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 4.
-/

public section

universe u v

set_option autoImplicit false

namespace Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)] [Group H]
variable (φ : ∀ i, H →* G i)

private def evalLetters (l : List (Σ i, G i)) : PushoutI φ :=
  (l.map fun a => of a.1 a.2).prod

private theorem evalLetters_cons (a : Σ i, G i) (l : List (Σ i, G i)) :
    evalLetters φ (a :: l) = of a.1 a.2 * evalLetters φ l :=
  rfl

private theorem evalLetters_append (l r : List (Σ i, G i)) :
    evalLetters φ (l ++ r) = evalLetters φ l * evalLetters φ r := by
  simp [evalLetters, List.prod_append]

private theorem evalLetters_pair_same {i : ι} (a b : G i) :
    evalLetters φ [⟨i, a⟩, ⟨i, b⟩] = evalLetters φ [⟨i, a * b⟩] := by
  simp [evalLetters, map_mul]

private theorem evalLetters_pair_base_left {i j : ι} (h : H) (b : G j) :
    evalLetters φ [⟨i, φ i h⟩, ⟨j, b⟩] = evalLetters φ [⟨j, φ j h * b⟩] := by
  simp [evalLetters, map_mul, of_apply_eq_base]

private theorem evalLetters_pair_base_right {i j : ι} (a : G i) (h : H) :
    evalLetters φ [⟨i, a⟩, ⟨j, φ j h⟩] = evalLetters φ [⟨i, a * φ i h⟩] := by
  simp [evalLetters, map_mul, of_apply_eq_base]

private theorem evalLetters_replicate (l : List (Σ i, G i)) (n : ℕ) :
    evalLetters φ (List.replicate n l).flatten = evalLetters φ l ^ n := by
  induction n with
  | zero => simp [evalLetters]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, evalLetters_append, ih, pow_succ']

/-- In the amalgamated free product of a nonempty family of groups along injective maps
`φ`, each finite-order element is conjugate to the image of a finite-order element of a factor. -/
theorem exists_factor_isOfFinOrder_isConj [Nonempty ι]
    (hφ : ∀ i, Function.Injective (φ i)) (x : PushoutI φ) (hx : IsOfFinOrder x) :
    ∃ (i : ι) (g : G i), IsOfFinOrder g ∧ IsConj (of i g) x := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have represented : ∃ l, evalLetters φ l = x := by
    clear hx
    induction x using PushoutI.induction_on with
    | of i g => exact ⟨[⟨i, g⟩], by simp [evalLetters]⟩
    | base h => exact ⟨[⟨i₀, φ i₀ h⟩], by simp [evalLetters, of_apply_eq_base]⟩
    | mul a b ha hb =>
      obtain ⟨l, rfl⟩ := ha
      obtain ⟨r, rfl⟩ := hb
      exact ⟨l ++ r, evalLetters_append φ l r⟩
  let P := fun n : ℕ => ∃ l : List (Σ i, G i), l.length = n ∧ IsConj (evalLetters φ l) x
  have hex : ∃ n, P n := by
    obtain ⟨l, rfl⟩ := represented
    exact ⟨l.length, l, rfl, IsConj.refl _⟩
  obtain ⟨l, hlen, hconj⟩ := Nat.find_spec hex
  have minimal (r : List (Σ i, G i)) (hr : IsConj (evalLetters φ r) x) :
      l.length ≤ r.length :=
    hlen.symm ▸ Nat.find_min' hex (show P r.length from ⟨r, rfl, hr⟩)
  have noShorterPair {p s : List (Σ i, G i)} {a b c : Σ i, G i}
      (hl : l = p ++ a :: b :: s)
      (hab : evalLetters φ [a, b] = evalLetters φ [c]) : False := by
    have heval : evalLetters φ (p ++ c :: s) = evalLetters φ l := by
      rw [hl]
      change evalLetters φ (p ++ ([c] ++ s)) = evalLetters φ (p ++ ([a, b] ++ s))
      simp only [evalLetters_append, hab]
    have h := minimal (p ++ c :: s) (heval ▸ hconj)
    simp [hl] at h
  rcases l with _ | ⟨a, tail⟩
  · exact ⟨i₀, 1, IsOfFinOrder.one, by simpa [evalLetters] using hconj⟩
  by_cases ht : tail = []
  · subst tail
    have h : IsConj (of a.1 a.2) x := by simpa [evalLetters] using hconj
    exact ⟨a.1, a.2, (of_injective hφ a.1).isOfFinOrder_iff.mp
      (h.symm.isOfFinOrder hx), h⟩
  have splitLast (r : List (Σ i, G i)) (hr : r ≠ []) :
      ∃ m b, r = m ++ [b] :=
    ⟨r.dropLast, r.getLast hr, (List.dropLast_append_getLast hr).symm⟩
  obtain ⟨m, b, rfl⟩ := splitLast tail ht
  have alternating : (a :: (m ++ [b])).IsChain (fun c d => c.1 ≠ d.1) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    rintro ⟨i, g⟩ ⟨j, k⟩ p s hl hij
    dsimp at hij
    subst j
    exact noShorterPair hl (evalLetters_pair_same φ g k)
  have outsideBase (c : Σ i, G i) (hc : c ∈ a :: (m ++ [b])) :
      c.2 ∉ (φ c.1).range := by
    rcases c with ⟨i, g⟩
    obtain ⟨p, s, hs, _⟩ := List.eq_append_cons_of_mem hc
    change g ∉ (φ i).range
    rintro ⟨h, rfl⟩
    rcases s with _ | ⟨⟨j, k⟩, s⟩
    · have hp : p ≠ [] := by
        rintro rfl
        simp at hs
      obtain ⟨p', ⟨j, k⟩, rfl⟩ := splitLast p hp
      exact noShorterPair (by simpa [List.append_assoc] using hs)
        (evalLetters_pair_base_right φ k h)
    · exact noShorterPair hs (evalLetters_pair_base_left φ h k)
  have distinctEnds : b.1 ≠ a.1 := by
    rcases a with ⟨i, g⟩
    rcases b with ⟨j, k⟩
    intro h
    dsimp at h
    subst j
    let shortened := m ++ [⟨i, k * g⟩]
    have hrotate : IsConj (evalLetters φ shortened) (evalLetters φ (⟨i, g⟩ :: (m ++ [⟨i, k⟩]))) := by
      apply isConj_iff.mpr
      refine ⟨of i g, ?_⟩
      rw [evalLetters_cons]
      simp [shortened, evalLetters, map_mul, mul_assoc]
    have h := minimal shortened (hrotate.trans hconj)
    simp [shortened] at h
  let l := a :: (m ++ [b])
  have boundaries : ∀ c ∈ l.getLast?, ∀ d ∈ l.head?, c.1 ≠ d.1 := by
    intro c hc d hd
    have hlast : l.getLast? = some b := by
      change ((a :: m) ++ [b]).getLast? = some b
      exact List.getLast?_concat
    have hhead : l.head? = some a := rfl
    simp only [hlast, hhead, Option.mem_some_iff] at hc hd
    subst c
    subst d
    exact distinctEnds
  obtain ⟨n, hn, hpow⟩ := (hconj.symm.isOfFinOrder hx).exists_pow_eq_one
  let letters := (List.replicate n l).flatten
  have memLetters (c : Σ i, G i) (hc : c ∈ letters) : c ∈ l := by
    obtain ⟨r, hr, hcr⟩ := List.mem_flatten.mp hc
    have heq : r = l := by simpa [List.mem_replicate, Nat.ne_of_gt hn] using hr
    exact heq ▸ hcr
  have copiesChain : letters.IsChain (fun c d => c.1 ≠ d.1) := by
    apply (List.isChain_flatten (L := List.replicate n l) (by simp [l])).mpr
    refine ⟨?_, List.isChain_replicate_of_rel _ boundaries⟩
    intro r hr
    have heq : r = l := by simpa [List.mem_replicate, Nat.ne_of_gt hn] using hr
    exact heq ▸ alternating
  let w : CoprodI.Word G :=
    ⟨letters, fun c hc heq => outsideBase c (memLetters c hc) ⟨1, (map_one _).trans heq.symm⟩,
      copiesChain⟩
  have hred : Reduced φ w := fun c hc => outsideBase c (memLetters c hc)
  have hprod : ofCoprodI w.prod = evalLetters φ letters := by
    simp [CoprodI.Word.prod, MonoidHom.map_list_prod, List.map_map, Function.comp_def, w,
      evalLetters]
  have heval : ofCoprodI w.prod = 1 := hprod.trans ((evalLetters_replicate φ l n).trans hpow)
  have hempty := hred.eq_empty_of_mem_range hφ ⟨1, (map_one _).trans heval.symm⟩
  have hnil : letters = [] := congrArg CoprodI.Word.toList hempty
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp [letters, l, List.replicate_succ, List.flatten_cons] at hnil

end Monoid.PushoutI

namespace Subgroup.amalgamatedProductAlong

open Monoid Monoid.CoprodI MulEquiv

variable {G : Type u} {H : Type v} [Group G] [Group H]
variable {A : Subgroup G} {B : Subgroup H}

/-- Every finite-order element of the free product of `G` and `H` amalgamated along
`e : A ≃* B` is conjugate to the image of a finite-order element of one of the two factors. -/
theorem exists_isOfFinOrder_isConj (e : A ≃* B) (x : Subgroup.amalgamatedProductAlong e)
    (hx : IsOfFinOrder x) :
    (∃ g : G, IsOfFinOrder g ∧ IsConj (left e g) x) ∨
      ∃ h : H, IsOfFinOrder h ∧ IsConj (right e h) x := by
  let φ := twoFactorAmalgamatingMaps A.subtype (B.subtype.comp e.toMonoidHom)
  have hinj : ∀ b, Function.Injective (φ b)
    | false => (ulift.symm : G ≃* twoFactorFamily G H false).injective.comp Subtype.coe_injective
    | true => (ulift.symm : H ≃* twoFactorFamily G H true).injective.comp
        (Subtype.coe_injective.comp e.injective)
  obtain ⟨b, g, hg, hc⟩ := PushoutI.exists_factor_isOfFinOrder_isConj φ hinj x hx
  cases b
  · let liftEquiv : twoFactorFamily G H false ≃* G := ulift
    have horder := (Function.Injective.isOfFinOrder_iff
      (f := liftEquiv.toMonoidHom) liftEquiv.injective).mpr hg
    refine Or.inl ⟨liftEquiv g, horder, ?_⟩
    change IsConj (PushoutI.of (φ := φ) false (liftEquiv.symm (liftEquiv g))) x
    rwa [MulEquiv.symm_apply_apply]
  · let liftEquiv : twoFactorFamily G H true ≃* H := ulift
    have horder := (Function.Injective.isOfFinOrder_iff
      (f := liftEquiv.toMonoidHom) liftEquiv.injective).mpr hg
    refine Or.inr ⟨liftEquiv g, horder, ?_⟩
    change IsConj (PushoutI.of (φ := φ) true (liftEquiv.symm (liftEquiv g))) x
    rwa [MulEquiv.symm_apply_apply]

end Subgroup.amalgamatedProductAlong
