/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Defs
import Lean.Elab.Tactic.Omega

/-!
# Repeated squaring in a monoid

Starting from `(A, 1)`, each step squares the first component and multiplies
the second component on the right by the old first component. After `k` steps,
the two components are `A ^ (2 ^ k)` and `A ^ (2 ^ k - 1)`. The module gives
the recursion equations and these power formulas both for the pair and for
its individual components.
-/

@[expose] public section

universe u

variable {α : Type u} [Monoid α]

/-- The repeated-squaring recursion attached to an input `A`, with
initial values `X₀ = A` and `Y₀ = 1` and updates
`X_{i+1} = X_i^2`, `Y_{i+1} = Y_i X_i`. -/
def repeatedSquaring (A : α) : ℕ → α × α
  | 0 => (A, 1)
  | k + 1 =>
      let outputs := repeatedSquaring A k
      (outputs.1 * outputs.1, outputs.2 * outputs.1)

/-- At stage zero, repeated squaring starts from the input `A` and the monoid identity. -/
theorem repeatedSquaring_zero (A : α) : repeatedSquaring A 0 = (A, 1) := rfl

/-- At a successor stage, repeated squaring squares the first output and right-multiplies
the second output by the previous first output. -/
theorem repeatedSquaring_succ (A : α) (k : ℕ) :
    repeatedSquaring A (k + 1) =
      ((repeatedSquaring A k).1 * (repeatedSquaring A k).1,
        (repeatedSquaring A k).2 * (repeatedSquaring A k).1) := rfl

/-- The first output `X_k` of the repeated-squaring recursion. -/
def repeatedSquaringX (A : α) (k : ℕ) : α :=
  (repeatedSquaring A k).1

/-- The second output `Y_k` of the repeated-squaring recursion. -/
def repeatedSquaringY (A : α) (k : ℕ) : α :=
  (repeatedSquaring A k).2

/-- The natural exponent `2^(k+1) - 1` splits as
`(2^k - 1) + 2^k`. -/
private theorem twoPowSuccPred_eq_add (k : ℕ) : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
  have hPowPos : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
  -- Rewrite the successor power once so the remaining arithmetic is linear.
  rw [Nat.pow_succ]
  omega

-- Proof sketch: prove by induction on `k`. The recursive step multiplies the previous first
-- component by itself and multiplies the previous second component by the previous first
-- component, so the exponents double and then add respectively.
/-- The repeated-squaring recursion returns the pair
`(X_k, Y_k) = (A^(2^k), A^(2^k - 1))`; equivalently, for `p = 2^k` it outputs
`A^p` and `A^(p - 1)`. -/
theorem repeatedSquaring_eq_powers (A : α) (k : ℕ) :
    repeatedSquaring A k = (A ^ (2 ^ k), A ^ (2 ^ k - 1)) := by
  induction k with
  | zero =>
      -- The initial pair is exactly `(A, 1) = (A^(2^0), A^(2^0 - 1))`.
      simp [repeatedSquaring]
  | succ k ih =>
      -- Expand one recursive step and substitute the inductive description of the previous pair.
      rw [repeatedSquaring, ih]
      apply Prod.ext
      · -- The first component squares the previous power, so its exponent doubles.
        calc
          A ^ (2 ^ k) * A ^ (2 ^ k) = A ^ (2 ^ k + 2 ^ k) := by
            rw [← pow_add]
          _ = A ^ (2 ^ (k + 1)) := by
            have hExponent : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
              rw [Nat.pow_succ]
              omega
            rw [hExponent]
      · -- The second component multiplies `A^(2^k - 1)` by `A^(2^k)`, so the exponents add.
        calc
          A ^ (2 ^ k - 1) * A ^ (2 ^ k) = A ^ ((2 ^ k - 1) + 2 ^ k) := by
            rw [← pow_add]
          _ = A ^ (2 ^ (k + 1) - 1) := by
            rw [twoPowSuccPred_eq_add]

-- Proof sketch: apply `Prod.fst` to `repeatedSquaring_eq_powers`.
/-- The first output of the repeated-squaring recursion is `A^(2^k)`. -/
theorem repeatedSquaringX_eq_pow (A : α) (k : ℕ) :
    repeatedSquaringX A k = A ^ (2 ^ k) := by
  -- Project the pair formula to the first coordinate.
  simpa [repeatedSquaringX] using congrArg Prod.fst (repeatedSquaring_eq_powers A k)

-- Proof sketch: apply `Prod.snd` to `repeatedSquaring_eq_powers`.
/-- The second output of the repeated-squaring recursion is `A^(2^k - 1)`. -/
theorem repeatedSquaringY_eq_pow_pred (A : α) (k : ℕ) :
    repeatedSquaringY A k = A ^ (2 ^ k - 1) := by
  -- Project the pair formula to the second coordinate.
  simpa [repeatedSquaringY] using congrArg Prod.snd (repeatedSquaring_eq_powers A k)
