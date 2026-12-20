/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Parity counts on finite intervals

On a nonempty closed natural interval, the sum of `(-1)^j` equals the
number of even positions minus the number of odd positions. This is zero
for even length and the sign of the starting parity for odd length.
The file defines the even and odd positions of `Fin k` and transports
the interval count to show that their difference on a closed interval
belongs to `{-1, 0, 1}`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 4.12.
-/

open scoped BigOperators

public section

namespace Fin

/-- The even positions of a finite ordinal. -/
@[expose] def evenPositions (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ j.1 % 2 = 0

/-- The odd positions of a finite ordinal. -/
@[expose] def oddPositions (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ j.1 % 2 = 1

/-- A position belongs to the even positions exactly when its value has remainder zero modulo two. -/
@[simp] theorem mem_evenPositions {k : ℕ} {j : Fin k} :
    j ∈ evenPositions k ↔ j.1 % 2 = 0 := by
  simp [evenPositions]

/-- A position belongs to the odd positions exactly when its value has remainder one modulo two. -/
@[simp] theorem mem_oddPositions {k : ℕ} {j : Fin k} :
    j ∈ oddPositions k ↔ j.1 % 2 = 1 := by
  simp [oddPositions]

end Fin

namespace Finset

/-- On a closed natural interval with ordered endpoints, the alternating sum is zero for even
length and has the sign of the starting parity for odd length. -/
lemma sum_Icc_neg_one_pow
    (a b : ℕ) (hab : a ≤ b) :
    Finset.sum (Finset.Icc a b) (fun j ↦ (-1 : ℤ) ^ j) =
      (-1 : ℤ) ^ a * (if Even (b + 1 - a) then 0 else 1) := by
  let e : Fin (b + 1 - a) ↪ ℕ :=
    ⟨fun t ↦ a + t.1, by
      intro x y hxy
      exact Fin.ext (Nat.add_left_cancel hxy)⟩
  have hmap : Finset.univ.map e = Finset.Icc a b := by
    -- Enumerate the natural interval by shifting the canonical order on `Fin (b + 1 - a)`.
    ext x
    constructor
    · intro hx
      rcases Finset.mem_map.mp hx with ⟨t, -, rfl⟩
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · change a ≤ a + t.1
        omega
      have ht : t.1 < b + 1 - a := t.2
      change a + t.1 ≤ b
      omega
    · intro hx
      rw [Finset.mem_map]
      refine ⟨⟨x - a, by
        have hx' := Finset.mem_Icc.mp hx
        omega⟩, by simp, ?_⟩
      have hx' := Finset.mem_Icc.mp hx
      change a + (x - a) = x
      omega
  rw [← hmap, Finset.sum_map]
  -- Factor out the fixed starting sign and then use the standard alternating sum on `Fin`.
  calc
    (∑ t : Fin (b + 1 - a), (-1 : ℤ) ^ (a + t.1))
        = ∑ t : Fin (b + 1 - a), ((-1 : ℤ) ^ a * (-1 : ℤ) ^ t.1) := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [pow_add]
    _ = (-1 : ℤ) ^ a * ∑ t : Fin (b + 1 - a), (-1 : ℤ) ^ t.1 := by
          rw [Finset.mul_sum]
    _ = (-1 : ℤ) ^ a * (if Even (b + 1 - a) then 0 else 1) := by
          rw [Fin.sum_neg_one_pow]

/-- On a closed natural interval with ordered endpoints, the number of even positions minus
the number of odd positions equals the alternating sum determined by the start and length. -/
lemma card_even_sub_card_odd_Icc
    (a b : ℕ) (hab : a ≤ b) :
    (((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 0).card : ℤ) -
      (((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 1).card : ℤ) =
        (-1 : ℤ) ^ a * (if Even (b + 1 - a) then 0 else 1) := by
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) (fun j : ℕ ↦ j % 2 = 1)
      (fun j ↦ (-1 : ℤ) ^ j)).symm
  have hnotOdd :
      (Finset.Icc a b).filter (fun j : ℕ ↦ ¬ (j % 2 = 1)) =
        (Finset.Icc a b).filter (fun j : ℕ ↦ j % 2 = 0) := by
    -- Modulo `2`, “not odd” is exactly “even”.
    ext j
    simp
  have heven :
      Finset.sum ((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 0) (fun j ↦ (-1 : ℤ) ^ j) =
        (((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 0).card : ℤ) := by
    -- Every term on the even subinterval contributes `+1`.
    calc
      Finset.sum ((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 0) (fun j ↦ (-1 : ℤ) ^ j) =
          Finset.sum ((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 0) (fun _ ↦ (1 : ℤ)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hj0 : j % 2 = 0 := by simpa using (Finset.mem_filter.mp hj).2
            exact (Nat.even_iff.2 hj0).neg_one_pow
      _ = (((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 0).card : ℤ) := by
            simp
  have hodd :
      Finset.sum ((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 1) (fun j ↦ (-1 : ℤ) ^ j) =
        -(((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 1).card : ℤ) := by
    -- Every term on the odd subinterval contributes `-1`.
    calc
      Finset.sum ((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 1) (fun j ↦ (-1 : ℤ) ^ j) =
          Finset.sum ((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 1) (fun _ ↦ (-1 : ℤ)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hj1 : j % 2 = 1 := by simpa using (Finset.mem_filter.mp hj).2
            exact (Nat.odd_iff.2 hj1).neg_one_pow
      _ = -(((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 1).card : ℤ) := by
            simp
  -- Split the interval sum into odd and even parts, then rewrite each part by its constant value.
  calc
    (((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 0).card : ℤ) -
        (((Finset.Icc a b).filter fun j : ℕ ↦ j % 2 = 1).card : ℤ) =
          Finset.sum (Finset.Icc a b) (fun j ↦ (-1 : ℤ) ^ j) := by
            rw [hsplit, hnotOdd, heven, hodd]
            ring
    _ = (-1 : ℤ) ^ a * (if Even (b + 1 - a) then 0 else 1) :=
      sum_Icc_neg_one_pow a b hab

end Finset

namespace Fin

/-- Mapping the even part of a closed finite interval along the value embedding gives the even
part of the corresponding natural interval. -/
private lemma map_even_Icc_valEmbedding
    {k : ℕ} (a b : Fin k) :
    ((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 0).map Fin.valEmbedding =
      (Finset.Icc (a : ℕ) b).filter fun j : ℕ ↦ j % 2 = 0 := by
  rw [← Fin.map_valEmbedding_Icc a b, Finset.filter_map]; rfl

/-- Mapping the odd part of a closed finite interval along the value embedding gives the odd
part of the corresponding natural interval. -/
private lemma map_odd_Icc_valEmbedding
    {k : ℕ} (a b : Fin k) :
    ((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 1).map Fin.valEmbedding =
      (Finset.Icc (a : ℕ) b).filter fun j : ℕ ↦ j % 2 = 1 := by
  rw [← Fin.map_valEmbedding_Icc a b, Finset.filter_map]; rfl

/-- The even-minus-odd cardinality difference on a closed finite interval with ordered endpoints
is an integer sign value. -/
lemma parityBalance_Icc_mem_signTypeRange
    {k : ℕ} {a b : Fin k} (hab : a ≤ b) :
    ((((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 0).card : ℤ) -
      (((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 1).card : ℤ))
      ∈ Set.range SignType.cast := by
  have hevenCard :
      (((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 0).card : ℤ) =
        (((Finset.Icc (a : ℕ) b).filter fun j : ℕ ↦ j % 2 = 0).card : ℤ) := by
    -- The even `Fin` interval and the even natural interval are related by an injective map.
    calc
      (((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 0).card : ℤ) =
          ((((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 0).map Fin.valEmbedding).card : ℤ) := by
            simp
      _ = (((Finset.Icc (a : ℕ) b).filter fun j : ℕ ↦ j % 2 = 0).card : ℤ) := by
            exact congrArg (fun n : ℕ ↦ (n : ℤ)) (congrArg Finset.card (map_even_Icc_valEmbedding a b))
  have hoddCard :
      (((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 1).card : ℤ) =
        (((Finset.Icc (a : ℕ) b).filter fun j : ℕ ↦ j % 2 = 1).card : ℤ) := by
    -- The same cardinality transport holds for odd positions.
    calc
      (((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 1).card : ℤ) =
          ((((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 1).map Fin.valEmbedding).card : ℤ) := by
            simp
      _ = (((Finset.Icc (a : ℕ) b).filter fun j : ℕ ↦ j % 2 = 1).card : ℤ) := by
            exact congrArg (fun n : ℕ ↦ (n : ℤ)) (congrArg Finset.card (map_odd_Icc_valEmbedding a b))
  have hnat :=
    Finset.card_even_sub_card_odd_Icc (a : ℕ) b (show (a : ℕ) ≤ b by exact hab)
  have hbalance :
      ((((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 0).card : ℤ) -
        (((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 1).card : ℤ)) =
          (-1 : ℤ) ^ (a : ℕ) * (if Even ((b : ℕ) + 1 - (a : ℕ)) then 0 else 1) := by
    calc
      ((((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 0).card : ℤ) -
          (((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 1).card : ℤ)) =
            (((Finset.Icc (a : ℕ) b).filter fun j : ℕ ↦ j % 2 = 0).card : ℤ) -
              (((Finset.Icc (a : ℕ) b).filter fun j : ℕ ↦ j % 2 = 1).card : ℤ) := by
                rw [hevenCard, hoddCard]
      _ = (-1 : ℤ) ^ (a : ℕ) * (if Even ((b : ℕ) + 1 - (a : ℕ)) then 0 else 1) := hnat
  rcases Nat.even_or_odd ((b : ℕ) + 1 - (a : ℕ)) with hlenEven | hlenOdd
  · -- Even-length intervals contribute total sum `0`.
    rw [ite_eq_left hlenEven] at hbalance
    refine ⟨0, ?_⟩
    simp [hbalance]
  · -- Odd-length intervals contribute the sign of the starting parity.
    rw [ite_eq_right (Nat.not_even_iff_odd.2 hlenOdd)] at hbalance
    rcases Nat.even_or_odd (a : ℕ) with haEven | haOdd
    · refine ⟨1, ?_⟩
      rw [haEven.neg_one_pow] at hbalance
      simp [hbalance]
    · refine ⟨-1, ?_⟩
      rw [haOdd.neg_one_pow] at hbalance
      simp [hbalance]

end Fin
