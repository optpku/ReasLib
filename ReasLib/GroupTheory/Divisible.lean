module

public import Mathlib.GroupTheory.Divisible

universe u

/-- In a monoid with `RootableBy G ℕ`, every element `g` has an `n`th root for each positive
natural number `n`. -/
public theorem RootableBy.exists_pow_eq_of_pos (G : Type u) [Monoid G] [RootableBy G ℕ]
    (g : G) (n : ℕ) (hn : 0 < n) : ∃ y : G, y ^ n = g :=
  RootableBy.surjective_pow G ℕ (Nat.ne_of_gt hn) g
