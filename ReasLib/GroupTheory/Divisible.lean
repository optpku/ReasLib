/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Divisible

/-!
# Roots of positive integral degree

In a monoid with `RootableBy G ℕ`, every positive natural power map is
surjective. The module exposes this in the form that each element has an
`n`th root for every positive natural number `n`.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 4.
-/

universe u

/-- In a monoid with `RootableBy G ℕ`, every element `g` has an `n`th root for each positive
natural number `n`. -/
public theorem RootableBy.exists_pow_eq_of_pos (G : Type u) [Monoid G] [RootableBy G ℕ]
    (g : G) (n : ℕ) (hn : 0 < n) : ∃ y : G, y ^ n = g :=
  RootableBy.surjective_pow G ℕ (Nat.ne_of_gt hn) g
