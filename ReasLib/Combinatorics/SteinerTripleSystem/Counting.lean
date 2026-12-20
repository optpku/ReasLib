/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SteinerTripleSystem
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/-!
# Counting in Steiner triple systems

Counting all pairs by their unique blocks gives three pairs per block.
Counting the points other than a fixed point gives two points per block
through that point. For a system on `Fin n`, these counts imply that six
divides `n * (n - 1)` and that `n - 1` is even when the order is positive.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.6.
-/

public section

namespace SteinerTripleSystem

open scoped BigOperators

/-- In a Steiner triple system on `Fin n`, counting each pair in its unique block gives
three pairs per block. -/
lemma choose_eq_three_mul_card_blocks {n : ℕ} {S : Set (Finset (Fin n))}
    (h : IsOn Finset.univ S) :
    Nat.choose n 2 = 3 * Nat.card {s : Finset (Fin n) // s ∈ S} := by
  classical
  let pairToBlockPair :
      {p : Finset (Fin n) // p ∈ Finset.univ.powersetCard 2} →
        Sigma fun s : {s : Finset (Fin n) // s ∈ S} ↦
          {p : Finset (Fin n) // p ∈ s.1.powersetCard 2} := fun p ↦
      let hs := Classical.choose (ExistsUnique.exists (h.pair_cover p.1 p.2))
      let hhs := Classical.choose_spec (ExistsUnique.exists (h.pair_cover p.1 p.2))
      ⟨⟨hs, hhs.1⟩, ⟨p.1, Finset.mem_powersetCard.mpr ⟨hhs.2, (Finset.mem_powersetCard.mp p.2).2⟩⟩⟩
  have hbij : Function.Bijective pairToBlockPair := by
    constructor
    · intro p q hpq
      exact Subtype.ext (congrArg (fun sp ↦ sp.2.1) hpq)
    · intro sp
      rcases sp with ⟨⟨s, hsS⟩, ⟨p, hp⟩⟩
      refine ⟨⟨p, ?_⟩, ?_⟩
      · rcases Finset.mem_powersetCard.mp hp with ⟨hps, hp2⟩
        exact Finset.mem_powersetCard.mpr ⟨fun a ha ↦ h.subset_ground _ hsS (hps ha), hp2⟩
      · -- Uniqueness of the covering block forces the forward map to recover `s`.
        have hpUniv : p ∈ Finset.univ.powersetCard 2 := by
          rcases Finset.mem_powersetCard.mp hp with ⟨hps, hp2⟩
          exact Finset.mem_powersetCard.mpr ⟨fun a ha ↦ h.subset_ground _ hsS (hps ha), hp2⟩
        have huniq := h.pair_cover p hpUniv
        have hs_eq : Classical.choose (ExistsUnique.exists huniq) = s := by
          apply ExistsUnique.unique huniq
          · exact Classical.choose_spec (ExistsUnique.exists huniq)
          · exact ⟨hsS, (Finset.mem_powersetCard.mp hp).1⟩
        cases hs_eq
        simp [pairToBlockPair]
  calc
    Nat.choose n 2 = Nat.card {p : Finset (Fin n) // p ∈ Finset.univ.powersetCard 2} := by
      rw [Nat.card_eq_finsetCard (Finset.univ.powersetCard 2), Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    _ = Nat.card
          (Sigma fun s : {s : Finset (Fin n) // s ∈ S} ↦
            {p : Finset (Fin n) // p ∈ s.1.powersetCard 2}) := by
      exact Nat.card_congr (Equiv.ofBijective pairToBlockPair hbij)
    _ = ∑ s : {s : Finset (Fin n) // s ∈ S},
          Nat.card {p : Finset (Fin n) // p ∈ s.1.powersetCard 2} := by
      rw [Nat.card_sigma]
    _ = ∑ _s : {s : Finset (Fin n) // s ∈ S}, 3 := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      rw [Nat.card_eq_finsetCard (s.1.powersetCard 2), Finset.card_powersetCard, h.sized s.2]
      norm_num
    _ = 3 * Nat.card {s : Finset (Fin n) // s ∈ S} := by
      simp [Nat.mul_comm]

/-- In a Steiner triple system on `Fin n`, the blocks through `x` partition the other
points into pairs, giving two points per block through `x`. -/
lemma pred_eq_two_mul_card_blocks_through {n : ℕ} {S : Set (Finset (Fin n))}
    (h : IsOn Finset.univ S) (x : Fin n) :
    n - 1 = 2 * Nat.card {s : Finset (Fin n) // s ∈ S ∧ x ∈ s} := by
  classical
  let pointToBlockPoint :
      {y : Fin n // y ≠ x} →
        Sigma fun s : {s : Finset (Fin n) // s ∈ S ∧ x ∈ s} ↦
          {y : Fin n // y ∈ s.1.erase x} := fun y ↦
      let p : Finset (Fin n) := insert x ({y.1} : Finset (Fin n))
      have hp : p ∈ Finset.univ.powersetCard 2 := by
        refine Finset.mem_powersetCard.mpr ?_
        refine ⟨by simp, ?_⟩
        have hx_not_mem : x ∉ ({y.1} : Finset (Fin n)) := by
          simpa [Finset.mem_singleton, eq_comm] using y.2
        rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_singleton]
      let hs := Classical.choose (ExistsUnique.exists (h.pair_cover p hp))
      let hhs := Classical.choose_spec (ExistsUnique.exists (h.pair_cover p hp))
      have hx_mem : x ∈ hs := hhs.2 (by simp [p])
      have hy_mem : y.1 ∈ hs := hhs.2 (by simp [p])
      ⟨⟨hs, hhs.1, hx_mem⟩, ⟨y.1, Finset.mem_erase.mpr ⟨y.2, hy_mem⟩⟩⟩
  have hbij : Function.Bijective pointToBlockPoint := by
    constructor
    · intro y z hyz
      exact Subtype.ext (congrArg (fun sp ↦ sp.2.1) hyz)
    · intro sp
      rcases sp with ⟨⟨s, hsS, hxS⟩, ⟨y, hy⟩⟩
      refine ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, ?_⟩
      -- The chosen block is unique because `{x, y}` is covered exactly once.
      have hpUniv : insert x ({y} : Finset (Fin n)) ∈ Finset.univ.powersetCard 2 := by
        refine Finset.mem_powersetCard.mpr ?_
        refine ⟨by simp, ?_⟩
        rw [Finset.card_insert_of_notMem]
        · simp
        · simpa [eq_comm] using (Finset.mem_erase.mp hy).1
      have huniq := h.pair_cover (insert x ({y} : Finset (Fin n))) hpUniv
      have hs_eq : Classical.choose (ExistsUnique.exists huniq) = s := by
        apply ExistsUnique.unique huniq
        · exact Classical.choose_spec (ExistsUnique.exists huniq)
        · refine ⟨hsS, ?_⟩
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hxS
          · exact Finset.mem_of_mem_erase hy
      cases hs_eq
      simp [pointToBlockPoint]
  calc
    n - 1 = Nat.card {y : Fin n // y ≠ x} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun y : Fin n ↦ y = x),
        Fintype.card_fin]
      simp
    _ = Nat.card
          (Sigma fun s : {s : Finset (Fin n) // s ∈ S ∧ x ∈ s} ↦
            {y : Fin n // y ∈ s.1.erase x}) := by
      exact Nat.card_congr (Equiv.ofBijective pointToBlockPoint hbij)
    _ = ∑ s : {s : Finset (Fin n) // s ∈ S ∧ x ∈ s},
          Nat.card {y : Fin n // y ∈ s.1.erase x} := by
      rw [Nat.card_sigma]
    _ = ∑ _s : {s : Finset (Fin n) // s ∈ S ∧ x ∈ s}, 2 := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      rw [Nat.card_eq_finsetCard (s.1.erase x), Finset.card_erase_of_mem s.2.2, h.sized s.2.1]
    _ = 2 * Nat.card {s : Finset (Fin n) // s ∈ S ∧ x ∈ s} := by
      simp [Nat.mul_comm]

/-- If a Steiner triple system exists on `Fin n`, counting all pairs gives
`6 ∣ n * (n - 1)`. -/
lemma six_dvd_mul_pred_of_isOn {n : ℕ} {S : Set (Finset (Fin n))}
    (h : IsOn Finset.univ S) :
    6 ∣ n * (n - 1) := by
  -- Count all pairs globally, then clear the factor `2` from `choose n 2`.
  refine ⟨Nat.card {s : Finset (Fin n) // s ∈ S}, ?_⟩
  have hdouble : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd : n * (n - 1) / 2 * 2 = n * (n - 1))
  calc
    n * (n - 1) = 2 * Nat.choose n 2 := hdouble.symm
    _ = 2 * (3 * Nat.card {s : Finset (Fin n) // s ∈ S}) := by
      rw [choose_eq_three_mul_card_blocks h]
    _ = (2 * 3) * Nat.card {s : Finset (Fin n) // s ∈ S} := by
      rw [Nat.mul_assoc]
    _ = 6 * Nat.card {s : Finset (Fin n) // s ∈ S} := by
      norm_num

/-- In a Steiner triple system of positive order `n`, counting the other points in the
blocks through a fixed point shows that `n - 1` is even. -/
lemma two_dvd_pred_of_isOn {n : ℕ} {S : Set (Finset (Fin n))}
    (hn : 0 < n) (h : IsOn Finset.univ S) :
    2 ∣ n - 1 := by
  let x : Fin n := ⟨0, hn⟩
  -- Count the points paired with `x`; each covering block through `x` contributes exactly two.
  exact ⟨Nat.card {s : Finset (Fin n) // s ∈ S ∧ x ∈ s}, pred_eq_two_mul_card_blocks_through h x⟩

end SteinerTripleSystem
