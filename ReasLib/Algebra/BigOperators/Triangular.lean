/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triangular numbers and sums of distinct indices

The sum of the first `k` positive integers, taken in the reals, is
`Nat.choose (k + 1) 2`. The formula is available for sums over `Finset.range k`
and over `Fin k`.

For any finite set of distinct natural indices, the sum of the indices increased
by one is bounded below by the triangular number for the set's cardinality.
The same bound applies to subsets of `Fin n`.
-/

open scoped BigOperators

public section

/-- The real sum of the first `k` positive integers is `Nat.choose (k + 1) 2`. -/
lemma sum_range_initial_segment_eq_choose (k : ℕ) :
    (∑ i ∈ Finset.range k, ((i : ℝ) + 1)) = (Nat.choose (k + 1) 2 : ℝ) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      norm_num [Nat.choose_succ_succ, Nat.choose_one_right]
      ring_nf

/-- Summing the positive integers indexed by `Fin k` gives `Nat.choose (k + 1) 2`. -/
lemma sum_univ_initial_segment_eq_choose (k : ℕ) :
    (∑ i : Fin k, (((i : ℕ) : ℝ) + 1)) = (Nat.choose (k + 1) 2 : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range fun i : ℕ ↦ ((i : ℝ) + 1)]
  exact sum_range_initial_segment_eq_choose k

/-- Among sets of `S.card` distinct natural numbers, the sum of the indices plus one
is minimized on the initial segment starting at zero. -/
lemma sum_of_distinct_nat_indices_ge_triangular (S : Finset ℕ) :
    (Nat.choose (S.card + 1) 2 : ℝ) ≤ ∑ t ∈ S, ((t : ℝ) + 1) := by
  classical
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have hrewrite :
      ∑ t ∈ S, ((t : ℝ) + 1) = ∑ i : Fin S.card, (((e i : ℕ) : ℝ) + 1) := by
    -- Enumerate `S` in increasing order.
    calc
      ∑ t ∈ S, ((t : ℝ) + 1) = ∑ t ∈ Finset.image e Finset.univ, ((t : ℝ) + 1) := by
        simp [e]
      _ = ∑ i : Fin S.card, (((e i : ℕ) : ℝ) + 1) := by
        simpa using
          (Finset.sum_image e.injective.injOn :
            (∑ t ∈ Finset.image e Finset.univ, ((t : ℝ) + 1)) =
              ∑ i ∈ Finset.univ, (((e i : ℕ) : ℝ) + 1))
  have hindex_le : ∀ i : Fin S.card, (i : ℕ) ≤ e i := by
    intro i
    -- The increasing enumeration of `S` dominates the identity on positions.
    have haux : ∀ m (hm : m < S.card), m ≤ e ⟨m, hm⟩ := by
      intro m hm
      induction m with
      | zero =>
          exact Nat.zero_le _
      | succ m hm_ind =>
          have hm' : m < S.card := Nat.lt_of_succ_lt hm
          have hltFin : (⟨m, hm'⟩ : Fin S.card) < ⟨m + 1, hm⟩ := by
            change m < m + 1
            exact Nat.lt_succ_self m
          have hlt : e ⟨m, hm'⟩ < e ⟨m + 1, hm⟩ := by
            exact e.strictMono hltFin
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (hm_ind hm') hlt)
    exact haux i.1 i.2
  have hpointwise :
      ∀ i : Fin S.card, (((i : ℕ) + 1 : ℝ)) ≤ (((e i : ℕ) : ℝ) + 1) := by
    intro i
    -- Apply the previous index bound termwise after adding one.
    exact_mod_cast Nat.succ_le_succ (hindex_le i)
  have hcompare :
      (∑ i : Fin S.card, (((i : ℕ) + 1 : ℝ))) ≤
        ∑ i : Fin S.card, (((e i : ℕ) : ℝ) + 1) := by
    -- Compare the two sums termwise.
    exact Finset.sum_le_sum fun i _ ↦ hpointwise i
  calc
    (Nat.choose (S.card + 1) 2 : ℝ) = ∑ i : Fin S.card, (((i : ℕ) + 1 : ℝ)) := by
      symm
      exact sum_univ_initial_segment_eq_choose S.card
    _ ≤ ∑ i : Fin S.card, (((e i : ℕ) : ℝ) + 1) := hcompare
    _ = ∑ t ∈ S, ((t : ℝ) + 1) := hrewrite.symm

/-- The sum of the values of the indices in `S : Finset (Fin n)`, each increased by one,
is at least `Nat.choose (S.card + 1) 2`. -/
lemma sum_of_distinct_fin_indices_ge_triangular {n : ℕ} (S : Finset (Fin n)) :
    (Nat.choose (S.card + 1) 2 : ℝ) ≤ ∑ t ∈ S, (((t : ℕ) : ℝ) + 1) := by
  classical
  have hrewrite :
      ∑ t ∈ S, (((t : ℕ) : ℝ) + 1) =
        ∑ u ∈ S.image (fun t : Fin n ↦ (t : ℕ)), ((u : ℝ) + 1) := by
    -- Replace the `Fin n`-indices by their distinct natural values.
    simpa using
      (Finset.sum_image Fin.val_injective.injOn :
        (∑ u ∈ S.image (fun t : Fin n ↦ (t : ℕ)), ((u : ℝ) + 1)) =
          ∑ t ∈ S, (((t : ℕ) : ℝ) + 1)).symm
  have hcard : (S.image fun t : Fin n ↦ (t : ℕ)).card = S.card := by
    -- Coercion `Fin n → ℕ` is injective.
    simpa using Finset.card_image_of_injective S Fin.val_injective
  calc
    (Nat.choose (S.card + 1) 2 : ℝ) =
        (Nat.choose ((S.image fun t : Fin n ↦ (t : ℕ)).card + 1) 2 : ℝ) := by
      rw [hcard]
    _ ≤ ∑ u ∈ S.image (fun t : Fin n ↦ (t : ℕ)), ((u : ℝ) + 1) :=
      sum_of_distinct_nat_indices_ge_triangular _
    _ = ∑ t ∈ S, (((t : ℕ) : ℝ) + 1) := hrewrite.symm
