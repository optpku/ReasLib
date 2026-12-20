/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
import Lean.Elab.Tactic.Omega

/-!
# Powers of a quadratic

Two applications of the binomial theorem give a monomial expansion for natural powers of a
quadratic with constant coefficient one.
-/

public section

open Finset

/-- Two binomial expansions express a natural power of `1 + b * t + d * t ^ 2`
as a sum of monomials in `t` over a commutative semiring. -/
theorem pow_one_add_mul_add_mul_sq {R : Type*} [CommSemiring R] (b d t : R) (k : ℕ) :
    (1 + b * t + d * t ^ 2) ^ k
      = ∑ i ∈ range (k + 1), ∑ l ∈ range (i + 1),
          ((k.choose i : R) * (i.choose l) * b ^ l * d ^ (i - l)) * t ^ (2 * i - l) := by
  rw [show (1 + b * t + d * t ^ 2) = (b * t + d * t ^ 2) + 1 by ring, add_pow]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, add_pow, sum_mul]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hl)
  have hexp : l + 2 * (i - l) = 2 * i - l := by omega
  rw [mul_pow, mul_pow, ← pow_mul]
  calc b ^ l * t ^ l * (d ^ (i - l) * t ^ (2 * (i - l))) * (i.choose l : R) * (k.choose i : R)
      = ((k.choose i : R) * (i.choose l) * b ^ l * d ^ (i - l)) * (t ^ l * t ^ (2 * (i - l))) := by
        ring
    _ = ((k.choose i : R) * (i.choose l) * b ^ l * d ^ (i - l)) * t ^ (2 * i - l) := by
        rw [← pow_add, hexp]
