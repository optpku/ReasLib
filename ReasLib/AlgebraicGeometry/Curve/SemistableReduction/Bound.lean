/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Order.Lattice.Nat

/-!
# Numerical bound for semistable reduction

For a natural number `g`, `semistableReductionPrime g` selects the
second prime strictly larger than `768 * g`. Writing this prime as
`ℓ`, the module defines the bound `(2 * g - 2) * (ℓ ^ (2 * g))!`
in the natural numbers.
-/

@[expose] public section

/-- The second prime strictly larger than `768 * g`. -/
noncomputable def semistableReductionPrime (g : ℕ) : ℕ :=
  let ℓ' := sInf {p : ℕ | 768 * g < p ∧ p.Prime}
  sInf {p : ℕ | ℓ' < p ∧ p.Prime}

/-- The natural-number bound `(2 * g - 2) * Nat.factorial (ℓ ^ (2 * g))`,
where `ℓ` is the second prime strictly larger than `768 * g`. -/
noncomputable def semistableReductionBound (g : ℕ) : ℕ :=
  (2 * g - 2) * Nat.factorial (semistableReductionPrime g ^ (2 * g))

