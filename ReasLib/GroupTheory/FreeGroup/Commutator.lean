/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.GroupTheory.CyclicWord
import all ReasLib.GroupTheory.CyclicWord
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Single commutators in free groups

A free-group element is a single commutator exactly when the reduced cyclic
word of its conjugacy class has a representative of the form
`u v w u⁻¹ v⁻¹ w⁻¹`. The three factors are lists of signed letters and may
be empty. The module calls this pattern a Wicks triple factorization.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

public section

open List
open scoped commutatorElement

universe u

variable {X : Type u}

namespace CyclicWord

/-- A cyclic word has Wicks triple factorization when one cyclic representative is
`u v w u⁻¹ v⁻¹ w⁻¹` for signed-letter lists `u`, `v`, and `w`, which may be empty. -/
@[expose] def HasWicksTripleFactorization (q : CyclicWord X) : Prop :=
  ∃ u v w : List (X × Bool),
    ((u ++ v ++ w ++ FreeGroup.invRev u ++ FreeGroup.invRev v ++ FreeGroup.invRev w :
      List (X × Bool)) : Cycle (X × Bool)) = q.1

end CyclicWord

namespace FreeGroup

private abbrev wicks (U V W : List (X × Bool)) : List (X × Bool) :=
  U ++ V ++ W ++ invRev U ++ invRev V ++ invRev W

private def IsMinimalTriple (g : ConjClasses (FreeGroup X)) (U V W : List (X × Bool)) : Prop :=
  ConjClasses.mk (mk (wicks U V W)) = g ∧
    ∀ P Q R, ConjClasses.mk (mk (wicks P Q R)) = g →
      U.length + V.length + W.length ≤ P.length + Q.length + R.length

private theorem IsMinimalTriple.shift {g : ConjClasses (FreeGroup X)}
    {U V W : List (X × Bool)} (h : IsMinimalTriple g U V W) :
    IsMinimalTriple g V W (invRev U) := by
  refine ⟨?_, fun P Q R hPQR => ?_⟩
  · refine Eq.trans ?_ h.1
    apply Cycle.conjClasses_mk_eq_of_isRotated
    simpa only [wicks, invRev_invRev, List.append_assoc] using
      (List.isRotated_append (l := V ++ W ++ invRev U ++ invRev V ++ invRev W) (l' := U))
  · simpa only [invRev_length, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h.2 P Q R hPQR

private theorem IsMinimalTriple.move_empty {g : ConjClasses (FreeGroup X)}
    {U V : List (X × Bool)} (h : IsMinimalTriple g U [] V) :
    IsMinimalTriple g U V [] := by
  refine ⟨?_, fun P Q R hPQR => ?_⟩
  · simpa [wicks] using h.1
  · simpa using h.2 P Q R hPQR

private theorem IsMinimalTriple.reduced_first {g : ConjClasses (FreeGroup X)}
    {U V W : List (X × Bool)} (h : IsMinimalTriple g U V W) : IsReduced U := by
  refine isReduced_iff_not_step.mpr fun P hP => ?_
  have heq : mk U = mk P := Red.exact.mpr ⟨P, hP.to_red, Red.refl⟩
  have hclass : ConjClasses.mk (mk (wicks P V W)) = g := by
    simpa only [wicks, ← mul_mk, ← inv_mk, heq] using h.1
  have hle := h.2 P V W hclass
  have hlen := hP.length
  omega

private abbrev Compatible (U V : List (X × Bool)) : Prop :=
  ∀ a ∈ U.getLast?, ∀ b ∈ V.head?, a.1 = b.1 → a.2 = b.2

private theorem IsMinimalTriple.join_first {g : ConjClasses (FreeGroup X)}
    {U V W : List (X × Bool)} (h : IsMinimalTriple g U V W) : Compatible U V := by
  rcases U.eq_nil_or_concat' with rfl | ⟨P, a, rfl⟩
  · simp [Compatible]
  cases V with
  | nil => simp [Compatible]
  | cons b Q =>
    intro x hx y hy hxy
    have hxa : a = x := by simpa using hx
    have hyb : b = y := by simpa using hy
    subst x
    subst y
    by_contra hsign
    have hab : invRev [a] = [b] := by
      obtain ⟨x, s⟩ := a
      obtain ⟨y, t⟩ := b
      change x = y at hxy
      subst y
      cases s <;> cases t <;> simp_all [invRev]
    -- Removing the cancelling junction shortens two blocks. Appending the
    -- inverse letter to the third block preserves the evaluated six-block word.
    have hb : mk [b] = (mk [a])⁻¹ := by rw [inv_mk, hab]
    have heq : mk (wicks (P ++ [a]) (b :: Q) W) = mk (wicks P Q (W ++ [b])) := by
      change mk (wicks (P ++ [a]) ([b] ++ Q) W) = _
      simp only [wicks, ← mul_mk, ← inv_mk, hb]
      group
    have hle := h.2 P Q (W ++ [b]) (heq ▸ h.1)
    simp only [List.length_append, List.length_cons] at hle
    omega

private theorem invRev_ne_nil {U : List (X × Bool)} (hU : U ≠ []) : invRev U ≠ [] := by
  intro h
  apply hU
  simpa only [invRev_invRev, invRev_empty] using congrArg invRev h

private theorem cyclicallyReduced_of_minimal_three {g : ConjClasses (FreeGroup X)}
    {U V W : List (X × Bool)} (h : IsMinimalTriple g U V W)
    (hU : U ≠ []) (hV : V ≠ []) (hW : W ≠ []) :
    IsCyclicallyReduced (wicks U V W) := by
  have h₁ := h.shift
  have h₂ := h₁.shift
  have h₃ := h₂.shift
  have h₄ := h₃.shift
  have h₅ := h₄.shift
  have hnU := invRev_ne_nil hU
  have hnV := invRev_ne_nil hV
  have hnW := invRev_ne_nil hW
  simp only [wicks, isCyclicallyReduced_iff, IsReduced, List.isChain_append,
    List.getLast?_append_of_ne_nil _ hV,
    List.getLast?_append_of_ne_nil _ hW, List.getLast?_append_of_ne_nil _ hnU,
    List.getLast?_append_of_ne_nil _ hnV, List.getLast?_append_of_ne_nil _ hnW]
  exact ⟨⟨⟨⟨⟨⟨h.reduced_first, h₁.reduced_first, h.join_first⟩,
    h₂.reduced_first, h₁.join_first⟩, h₃.reduced_first, h₂.join_first⟩,
    h₄.reduced_first, h₃.join_first⟩, h₅.reduced_first, h₄.join_first⟩,
    by
      have hUV := List.append_ne_nil_of_left_ne_nil hU V
      have hUVW := List.append_ne_nil_of_left_ne_nil hUV W
      have h₄ne := List.append_ne_nil_of_left_ne_nil hUVW (invRev U)
      have h₅ne := List.append_ne_nil_of_left_ne_nil h₄ne (invRev V)
      simpa only [List.head?_append_of_ne_nil _ h₅ne, List.head?_append_of_ne_nil _ h₄ne,
        List.head?_append_of_ne_nil _ hUVW, List.head?_append_of_ne_nil _ hUV,
        List.head?_append_of_ne_nil _ hU, invRev_invRev] using h₅.join_first⟩

private theorem cyclicallyReduced_of_minimal_two {g : ConjClasses (FreeGroup X)}
    {U V : List (X × Bool)} (h : IsMinimalTriple g U V [])
    (hU : U ≠ []) (hV : V ≠ []) : IsCyclicallyReduced (wicks U V []) := by
  have h₁ := h.shift.move_empty
  have h₂ := h₁.shift.move_empty
  have h₃ := h₂.shift.move_empty
  have hnU := invRev_ne_nil hU
  have hnV := invRev_ne_nil hV
  simp only [wicks, invRev_empty, List.append_nil, isCyclicallyReduced_iff, IsReduced,
    List.isChain_append,
    List.getLast?_append_of_ne_nil _ hV, List.getLast?_append_of_ne_nil _ hnU,
    List.getLast?_append_of_ne_nil _ hnV]
  exact ⟨⟨⟨⟨h.reduced_first, h₁.reduced_first, h.join_first⟩,
    h₂.reduced_first, h₁.join_first⟩, h₃.reduced_first, h₂.join_first⟩,
    by
      have hUV := List.append_ne_nil_of_left_ne_nil hU V
      have h₃ne := List.append_ne_nil_of_left_ne_nil hUV (invRev U)
      simpa only [List.head?_append_of_ne_nil _ h₃ne, List.head?_append_of_ne_nil _ hUV,
        List.head?_append_of_ne_nil _ hU, invRev_invRev] using h₃.join_first⟩

private theorem minimal_single_empty {g : ConjClasses (FreeGroup X)}
    {U : List (X × Bool)} (h : IsMinimalTriple g U [] []) : U = [] := by
  have heq : mk (wicks U [] []) = mk (wicks [] [] [] : List (X × Bool)) := by
    simp [wicks, ← mul_mk, ← inv_mk, ← one_eq_mk]
  have hle := h.2 [] [] [] (heq ▸ h.1)
  simpa using hle

private theorem cyclicallyReduced_of_minimal {g : ConjClasses (FreeGroup X)}
    {U V W : List (X × Bool)} (h : IsMinimalTriple g U V W) :
    IsCyclicallyReduced (wicks U V W) := by
  by_cases hU : U = []
  · subst U
    have hs : IsMinimalTriple g V W [] := by simpa only [invRev_empty] using h.shift
    have hr : wicks ([] : List (X × Bool)) V W = wicks V W [] := by simp [wicks]
    rw [hr]
    by_cases hV : V = []
    · subst V
      have ht : IsMinimalTriple g W [] [] := by simpa only [invRev_empty] using hs.shift
      simp [wicks, minimal_single_empty ht]
    by_cases hW : W = []
    · subst W
      simp [wicks, minimal_single_empty hs]
    exact cyclicallyReduced_of_minimal_two hs hV hW
  by_cases hV : V = []
  · subst V
    have hr : wicks U [] W = wicks U W [] := by simp [wicks]
    rw [hr]
    by_cases hW : W = []
    · subst W
      simp [wicks, minimal_single_empty h]
    exact cyclicallyReduced_of_minimal_two h.move_empty hU hW
  by_cases hW : W = []
  · subst W
    exact cyclicallyReduced_of_minimal_two h hU hV
  exact cyclicallyReduced_of_minimal_three h hU hV hW

private theorem mk_wicks (U V W : List (X × Bool)) :
    mk (wicks U V W) = ⁅mk U * mk V, mk W * (mk U)⁻¹⁆ := by
  simp only [wicks, ← mul_mk, ← inv_mk, commutatorElement_def]
  group

/-- An element of a free group is a single commutator if and only if the canonical reduced
cyclic word of its conjugacy class has a representative of the form `u v w u⁻¹ v⁻¹ w⁻¹`. -/
theorem mem_commutatorSet_iff_hasWicksTripleFactorization (g : FreeGroup X) :
    g ∈ commutatorSet (FreeGroup X) ↔
      (CyclicWord.conjClassesEquiv.symm (ConjClasses.mk g)).HasWicksTripleFactorization := by
  classical
  let q := CyclicWord.conjClassesEquiv.symm (ConjClasses.mk g)
  have hq : CyclicWord.toConjClasses q = ConjClasses.mk g :=
    CyclicWord.conjClassesEquiv.apply_symm_apply _
  constructor
  · intro hg
    obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.mp hg
    let P (n : ℕ) := ∃ U V W : List (X × Bool),
      U.length + V.length + W.length = n ∧
        ConjClasses.mk (mk (wicks U V W)) = ConjClasses.mk g
    have hex : ∃ n, P n := by
      refine ⟨_, a.toWord, b.toWord, [], rfl, congrArg ConjClasses.mk ?_⟩
      simpa only [wicks, invRev_empty, List.append_nil, ← mul_mk, ← inv_mk, mk_toWord,
        commutatorElement_def] using hab
    obtain ⟨U, V, W, hlen, hclass⟩ := Nat.find_spec hex
    have hmin : IsMinimalTriple (ConjClasses.mk g) U V W :=
      ⟨hclass, fun A B C hABC => hlen.trans_le (Nat.find_min' hex ⟨A, B, C, rfl, hABC⟩)⟩
    let w : CyclicWord X := ⟨wicks U V W,
      Cycle.isCyclicallyReduced_coe_iff.mpr (cyclicallyReduced_of_minimal hmin)⟩
    have hw : w = q := by
      apply CyclicWord.conjClassesEquiv.injective
      change CyclicWord.toConjClasses w = CyclicWord.toConjClasses q
      rw [hq]
      exact hclass
    exact ⟨U, V, W, congrArg Subtype.val hw⟩
  · rintro ⟨U, V, W, h⟩
    have hred : ((wicks U V W : List (X × Bool)) : Cycle (X × Bool)).IsCyclicallyReduced :=
      h ▸ q.2
    have hw : (⟨wicks U V W, hred⟩ : CyclicWord X) = q := Subtype.ext h
    have hclass : ConjClasses.mk (mk (wicks U V W)) = ConjClasses.mk g := by
      rw [← CyclicWord.toConjClasses_mk hred, hw, hq]
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
    rw [mk_wicks, conjugate_commutatorElement] at hc
    rw [← hc]
    exact commutator_mem_commutatorSet _ _

end FreeGroup

end
