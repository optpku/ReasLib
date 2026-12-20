/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SteinerTripleSystem.Counting
public import Mathlib.Data.Nat.ModEq
import ReasLib.Combinatorics.SteinerTripleSystem.Bose
import ReasLib.Combinatorics.SteinerTripleSystem.Skolem
import ReasLib.Combinatorics.SteinerTripleSystem.Transport
import Mathlib.Tactic.IntervalCases

/-!
# Existence of Steiner triple systems

For positive `n`, the ground set `Fin n` admits a Steiner triple system exactly
when `n` is congruent to one or three modulo six. Counting pairs and the blocks
through a point gives the necessary divisibility conditions.

The construction for order one uses the empty block family. The other orders
congruent to one are obtained from the Skolem construction, and those congruent
to three from the Bose construction, by relabeling their points onto `Fin n`.
-/

public section

namespace SteinerTripleSystem

/-- A positive natural number `n` with `6 ∣ n * (n - 1)` and `2 ∣ n - 1`
is congruent to `1` or `3` modulo `6`. -/
lemma modEq_one_or_three_of_dvd {n : ℕ}
    (hn : 0 < n) (hsix : 6 ∣ n * (n - 1)) (htwo : 2 ∣ n - 1) :
    n ≡ 1 [MOD 6] ∨ n ≡ 3 [MOD 6] := by
  have hthree : 3 ∣ n * (n - 1) := dvd_trans (by decide : 3 ∣ 6) hsix
  rcases hthree with ⟨a, ha⟩
  rcases htwo with ⟨b, hb⟩
  have hn : n = 2 * b + 1 := by
    omega
  have hbdecomp : b % 3 + 3 * (b / 3) = b := Nat.mod_add_div b 3
  have hb_lt : b % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases hmod : b % 3
  · have hnmod : n % 6 = 1 := by
      omega
    left
    simpa [hnmod] using (Nat.mod_modEq n 6).symm
  · have hnmod : n % 6 = 3 := by
      omega
    right
    simpa [hnmod] using (Nat.mod_modEq n 6).symm
  · exfalso
    have hnform : n = 6 * (b / 3) + 5 := by
      omega
    have hprodmod : (n * (n - 1)) % 3 = 2 := by
      rw [hnform]
      simp [Nat.add_mod, Nat.mul_mod]
    rw [ha] at hprodmod
    simp at hprodmod

/-- Every natural number congruent to `1` modulo `6` has the form `1 + 6 * k`. -/
lemma exists_eq_one_add_six_mul_of_modEq_one {n : ℕ} (hmod : n ≡ 1 [MOD 6]) :
    ∃ k : ℕ, n = 1 + 6 * k := by
  have hle : 1 ≤ n := by
    -- Rewriting through the division algorithm makes the lower bound explicit.
    have hmod' : n % 6 = 1 := by
      simpa [Nat.ModEq] using hmod
    rw [← Nat.mod_add_div n 6, hmod']
    omega
  exact (Nat.modEq_iff_exists_eq_add hle).mp hmod.symm

/-- Every natural number congruent to `3` modulo `6` has the form `3 + 6 * k`. -/
lemma exists_eq_three_add_six_mul_of_modEq_three {n : ℕ} (hmod : n ≡ 3 [MOD 6]) :
    ∃ k : ℕ, n = 3 + 6 * k := by
  have hle : 3 ≤ n := by
    -- Rewriting through the division algorithm makes the lower bound explicit.
    have hmod' : n % 6 = 3 := by
      simpa [Nat.ModEq] using hmod
    rw [← Nat.mod_add_div n 6, hmod']
    omega
  exact (Nat.modEq_iff_exists_eq_add hle).mp hmod.symm

/-- The empty block family is a Steiner triple system on `Fin 1`. -/
lemma existsOnFin_one :
    ∃ S : Set (Finset (Fin 1)), IsOn Finset.univ S := by
  classical
  refine ⟨∅, IsOn.ofSubsetGroundSizedAndPairCover ?_ ?_ ?_⟩
  · -- No block belongs to the empty family.
    intro s hs
    simp at hs
  · -- Uniformity is vacuous because the family is empty.
    intro s hs
    simp at hs
  · -- There are no `2`-subsets of a singleton ground set.
    intro p hp
    have hp_card : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
    have hp_le : p.card ≤ 1 := by
      exact le_trans (Finset.card_le_univ p) (by simp)
    omega

/-- Every order `n` congruent to `1` modulo `6` admits a Steiner triple system on `Fin n`.
The singleton case uses the empty block family and the higher orders use the Skolem construction. -/
theorem existsOnFin_of_modEq_one {n : ℕ} (hmod : n ≡ 1 [MOD 6]) :
    ∃ S : Set (Finset (Fin n)), IsOn Finset.univ S := by
  obtain ⟨k, hk⟩ := exists_eq_one_add_six_mul_of_modEq_one hmod
  rcases k with _ | k
  · -- The base case `n = 1` is handled directly by the empty-family Steiner system.
    rw [hk]
    simpa using existsOnFin_one
  · exact existsOnFin_of_cardEq (skolemExistsOnSucc k) (by
      -- The model type has exactly `6 * (k + 1) + 1` points, which matches the branch normal form.
      rw [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_fin, hk]
      omega)

/-- Every order `n` congruent to `3` modulo `6` admits a Steiner triple system on `Fin n`
by relabeling a Bose system. -/
theorem existsOnFin_of_modEq_three {n : ℕ} (hmod : n ≡ 3 [MOD 6]) :
    ∃ S : Set (Finset (Fin n)), IsOn Finset.univ S := by
  obtain ⟨k, hk⟩ := exists_eq_three_add_six_mul_of_modEq_three hmod
  exact existsOnFin_of_cardEq (boseExistsOn k) (by
    -- The Bose model type has exactly `3 * (2 * k + 1) = 3 + 6k` points.
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, hk]
    omega)

/-- There is a Steiner triple system on `Fin n` whenever `n` is congruent to `1` or `3` modulo `6`. -/
theorem existsOnFin_of_modEq {n : ℕ} (hmod : n ≡ 1 [MOD 6] ∨ n ≡ 3 [MOD 6]) :
    ∃ S : Set (Finset (Fin n)), IsOn Finset.univ S := by
  rcases hmod with hmod | hmod
  · exact existsOnFin_of_modEq_one hmod
  · exact existsOnFin_of_modEq_three hmod

/-- For positive `n`, the universal ground set of `Fin n` supports a Steiner triple system
exactly when `n` is congruent to `1` or `3` modulo `6`. -/
theorem existsOnFin_iff_modEq (n : ℕ) (hn : 0 < n) :
    (∃ S : Set (Finset (Fin n)), IsOn Finset.univ S) ↔
      n ≡ 1 [MOD 6] ∨ n ≡ 3 [MOD 6] := by
  constructor
  · rintro ⟨S, hS⟩
    exact modEq_one_or_three_of_dvd hn (six_dvd_mul_pred_of_isOn hS) (two_dvd_pred_of_isOn hn hS)
  · exact existsOnFin_of_modEq

/-- A Steiner triple system of positive order `n` on `Fin n` exists exactly when
`n` is congruent to `1` or `3` modulo `6`. -/
theorem existsOfOrder_iff_modEq (n : ℕ) (hn : 0 < n) :
    (∃ S : Set (Finset (Fin n)), IsOfOrder n Finset.univ S) ↔
      n ≡ 1 [MOD 6] ∨ n ≡ 3 [MOD 6] := by
  simpa only [isOfOrder_univ_iff_isOn] using existsOnFin_iff_modEq n hn

end SteinerTripleSystem
