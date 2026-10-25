/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ReasLib

/-- A shifted real power expands about another center with factorial-ratio binomial coefficients. -/
theorem sub_pow_eq_sum_factorial_div
    (a b : ℝ) (n : ℕ) (x : ℝ) :
    (x - a) ^ n =
      Finset.sum (Finset.range (n + 1))
        (fun m =>
          ((Nat.factorial n : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
            (b - a) ^ (n - m) * (x - b) ^ m) := by
  calc
    (x - a) ^ n = ((x - b) + (b - a)) ^ n := by ring
    _ =
        Finset.sum (Finset.range (n + 1))
          (fun m =>
            (x - b) ^ m * (b - a) ^ (n - m) * (Nat.choose n m : ℝ)) := by
            simpa using add_pow (x - b) (b - a) n
    _ =
        Finset.sum (Finset.range (n + 1))
          (fun m =>
            ((Nat.factorial n : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
              (b - a) ^ (n - m) * (x - b) ^ m) := by
            refine Finset.sum_congr rfl ?_
            intro m hm
            have hmle : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
            rw [Nat.cast_choose (K := ℝ) hmle]
            simp [mul_assoc, mul_left_comm, mul_comm]

end ReasLib
