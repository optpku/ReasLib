/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Triangular numbers

`Nat.triangle n` is the sum of the first `n` positive natural numbers.
It starts at zero and increases from index `n` to index `n + 1` by
`n + 1`. The sequence is strictly increasing and its term at `k + 1`
is at least `k`.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 1.5.
-/

@[expose] public section

/-- Triangular numbers: `triangle n = 1 + 2 + … + n`. -/
def Nat.triangle : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.triangle n + (n + 1)

/-- The zeroth triangular number is zero. -/
@[simp] lemma Nat.triangle_zero : Nat.triangle 0 = 0 := rfl

/-- The next triangular number is obtained by adding the next natural number. -/
lemma Nat.triangle_succ' (n : ℕ) :
    Nat.triangle (n + 1) = Nat.triangle n + (n + 1) := rfl

/-- The triangular numbers form a strictly increasing sequence. -/
lemma triangle_strictMono : StrictMono Nat.triangle := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  have hpos : 0 < n + 1 := Nat.succ_pos _
  have hlt : Nat.triangle n < Nat.triangle n + (n + 1) :=
    Nat.lt_add_of_pos_right hpos
  simpa [Nat.triangle_succ', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlt

/-- Every natural number is at most the next triangular number. -/
lemma le_triangle_succ (k : ℕ) : k ≤ Nat.triangle (k + 1) := by
  have hk : k ≤ Nat.triangle k + k := Nat.le_add_left _ _
  have hk' : k + 1 ≤ Nat.triangle k + k + 1 := Nat.succ_le_succ hk
  have hrew : Nat.triangle k + k + 1 = Nat.triangle (k + 1) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (Nat.triangle_succ' k).symm
  have hk'' : k + 1 ≤ Nat.triangle (k + 1) := by simpa [hrew] using hk'
  exact Nat.le_trans (Nat.le_succ _) hk''

end
