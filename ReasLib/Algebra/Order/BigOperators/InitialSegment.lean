/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Extremal products and sums of a decreasing sequence
-/

public section

open Finset

/-- A decreasing sequence has largest product on an initial segment among
all sets of indices of a given cardinality. -/
@[to_additive /-- A decreasing sequence has largest sum on an initial segment among
all sets of indices of a given cardinality. -/]
theorem Antitone.prod_le_prod_range {M : Type*} [CommMonoid M] [Preorder M] [MulLeftMono M]
    {f : ℕ → M} (hf : Antitone f) (s : Finset ℕ) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ range s.card, f i := by
  let e := s.orderEmbOfFin rfl
  have hle (k : ℕ) (hk : k < s.card) : k ≤ e ⟨k, hk⟩ := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (Nat.lt_of_succ_lt hk)).trans_lt (e.strictMono (by exact Nat.lt_succ_self k))
  calc
    ∏ i ∈ s, f i = ∏ i : Fin s.card, f (e i) := by
      exact (congrArg (fun t => t.prod f) (s.map_orderEmbOfFin_univ rfl).symm).trans
        (prod_map _ _ _)
    _ ≤ ∏ i : Fin s.card, f i := prod_le_prod fun i _ => hf (hle i i.isLt)
    _ = _ := Fin.prod_univ_eq_prod_range _ _
