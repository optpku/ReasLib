/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Bounds in conditionally complete lattices

If every element of one nonempty set lies below every element of a second
nonempty set, the first is bounded above, the second is bounded below, and
the first supremum is at most the second infimum. In a conditionally complete
linear order with strictly monotone left addition, a nonempty bounded-above
set contains a point within any positive additive tolerance of its supremum.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I* (2025), Section 1.2.
-/

/-- If every element of a nonempty set `A` is below every element of a nonempty set
`B`, then `A` is bounded above, `B` is bounded below, and `sSup A ≤ sInf B`. -/
public theorem csSup_le_csInf_of_forall_le {α : Type*} [ConditionallyCompleteLattice α]
    {A B : Set α} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) :
    BddAbove A ∧ BddBelow B ∧ sSup A ≤ sInf B := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨⟨b, fun _ hx => h _ hx b hb⟩, ⟨a, fun _ hy => h a ha _ hy⟩, ?_⟩
  exact csSup_le ⟨a, ha⟩ fun x hx => le_csInf ⟨b, hb⟩ fun y hy => h x hx y hy

/-- For a nonempty bounded-above set `S` and a positive tolerance `ε`, some member
of `S` lies strictly above `sSup S - ε` and at or below `sSup S`. -/
public theorem exists_mem_between_sub_csSup {α : Type*} [ConditionallyCompleteLinearOrder α]
    [AddGroup α] [AddLeftStrictMono α] {S : Set α} (hS : S.Nonempty) (hSb : BddAbove S)
    {ε : α} (hε : 0 < ε) :
    ∃ x ∈ S, sSup S - ε < x ∧ x ≤ sSup S := by
  obtain ⟨x, hxS, hx⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) hε)
  exact ⟨x, hxS, hx, le_csSup hSb hxS⟩
