/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fin.SuccPred

/-!
# Numerals in finite index types

Numerals in `Fin n` agree exactly when their residues modulo `n` agree.
For in-range numerals, the lemmas compute `Fin.succ` and `Fin.castSucc`
and identify the index constructed with an explicit bound. The file also
supplies simplification rules for small numerals written as repeated
additions of one.
-/

public section

namespace Fin

/-- The successor of an in-range numeral in `Fin (n + 1)` is the next numeral in `Fin (n + 2)`. -/
@[simp] theorem succ_ofNat_eq_of_lt {n k : ℕ} (h : k < n + 1) :
    (ofNat(k) : Fin (n + 1)).succ = (ofNat(k + 1) : Fin (n + 2)) := by
  apply Fin.ext
  change k % (n + 1) + 1 = (k + 1) % (n + 2)
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.succ_lt_succ h)]

/-- The numeral formed from `0 + 1` in `Fin (n + 1)` equals `1`. -/
@[simp high] theorem ofNat_zero_add_one {n : ℕ} :
    (ofNat(0 + 1) : Fin (n + 1)) = 1 := rfl

/-- The numeral formed from `0 + 1 + 1` in `Fin (n + 1)` equals `2`. -/
@[simp high] theorem ofNat_zero_add_one_add_one {n : ℕ} :
    (ofNat(0 + 1 + 1) : Fin (n + 1)) = 2 := rfl

/-- The numeral formed from `0 + 1 + 1 + 1` in `Fin (n + 1)` equals `3`. -/
@[simp high] theorem ofNat_zero_add_one_add_one_add_one {n : ℕ} :
    (ofNat(0 + 1 + 1 + 1) : Fin (n + 1)) = 3 := rfl

/-- The successor of `3` in `Fin (m + 4)` is `4` in `Fin (m + 4 + 1)`. -/
@[simp high] theorem succ_three {m : ℕ} :
    (3 : Fin (m + 4)).succ = (4 : Fin (m + 4 + 1)) := by
  apply Fin.ext
  simp

/-- The successor of `4` in `Fin (m + 5)` is `5` in `Fin (m + 5 + 1)`. -/
@[simp high] theorem succ_four {m : ℕ} :
    (4 : Fin (m + 5)).succ = (5 : Fin (m + 5 + 1)) := by
  apply Fin.ext
  simp

/-- The successor of `5` in `Fin (m + 6)` is `6` in `Fin (m + 6 + 1)`. -/
@[simp high] theorem succ_five {m : ℕ} :
    (5 : Fin (m + 6)).succ = (6 : Fin (m + 6 + 1)) := by
  apply Fin.ext
  simp

/-- The successor of `6` in `Fin (m + 7)` is `7` in `Fin (m + 7 + 1)`. -/
@[simp high] theorem succ_six {m : ℕ} :
    (6 : Fin (m + 7)).succ = (7 : Fin (m + 7 + 1)) := by
  apply Fin.ext
  simp

/-- The numeral formed from `3 + 1` in `Fin (m + 1)` equals `4`. -/
@[simp high] theorem ofNat_three_add_one {m : ℕ} :
    (ofNat(3 + 1) : Fin (m + 1)) = 4 := rfl

/-- The numeral formed from `3 + 1 + 1` in `Fin (m + 1)` equals `5`. -/
@[simp high] theorem ofNat_three_add_one_add_one {m : ℕ} :
    (ofNat(3 + 1 + 1) : Fin (m + 1)) = 5 := rfl

/-- The numeral formed from `3 + 1 + 1 + 1` in `Fin (m + 1)` equals `6`. -/
@[simp high] theorem ofNat_three_add_one_add_one_add_one {m : ℕ} :
    (ofNat(3 + 1 + 1 + 1) : Fin (m + 1)) = 6 := rfl

/-- The numeral formed from `3 + 1 + 1 + 1 + 1` in `Fin (m + 1)` equals `7`. -/
@[simp high] theorem ofNat_three_add_one_add_one_add_one_add_one {m : ℕ} :
    (ofNat(3 + 1 + 1 + 1 + 1) : Fin (m + 1)) = 7 := rfl

/-- The numeral formed from `7 + 1` in `Fin (m + 1)` equals `8`. -/
@[simp high] theorem ofNat_seven_add_one {m : ℕ} :
    (ofNat(7 + 1) : Fin (m + 1)) = 8 := rfl

/-- The numeral formed from `7 + 1 + 1` in `Fin (m + 1)` equals `9`. -/
@[simp high] theorem ofNat_seven_add_one_add_one {m : ℕ} :
    (ofNat(7 + 1 + 1) : Fin (m + 1)) = 9 := rfl

/-- Two numerals in `Fin n` are equal exactly when their natural residues modulo `n` are equal. -/
@[simp] theorem ofNat_eq_ofNat_iff {n a b : ℕ} [NeZero n] :
    ((ofNat(a) : Fin n) = ofNat(b)) ↔ a % n = b % n :=
  Fin.ext_iff

/-- Embedding an in-range numeral from `Fin (n + 1)` into `Fin (n + 2)` with
`Fin.castSucc` preserves the numeral. -/
@[simp] theorem castSucc_ofNat_eq_of_lt {n k : ℕ} (h : k < n + 1) :
    (ofNat(k) : Fin (n + 1)).castSucc = (ofNat(k) : Fin (n + 2)) := by
  apply Fin.ext
  change k % (n + 1) = k % (n + 2)
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt h)]

/-- Constructing an index of `Fin (n + 1)` from an in-range natural number
gives the corresponding numeral. -/
@[simp] theorem mk_eq_ofNat_of_lt {n k : ℕ} (h : k < n + 1) :
    (⟨k, h⟩ : Fin (n + 1)) = ofNat(k) := by
  apply Fin.ext
  change k = k % (n + 1)
  exact (Nat.mod_eq_of_lt h).symm

end Fin
