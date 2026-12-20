/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Identities

/-!
# A weighted square identity

In a commutative ring, suppose the weights `a` and `b` sum to one.
`weighted_square_defect_eq` shows that the weighted sum of the squares of `u` and `v`
minus the square of their weighted sum is `a * b * (u - v)^2`.
-/

@[expose] public section

/-- For two weights with sum one, the weighted square defect equals the product of the weights times the squared difference. -/
lemma weighted_square_defect_eq
    {R : Type*} [CommRing R] {a b u v : R} (hab : a + b = 1) :
    a * u ^ (2 : ℕ) + b * v ^ (2 : ℕ) - (a * u + b * v) ^ (2 : ℕ) =
      a * b * (u - v) ^ (2 : ℕ) := by
  have hb' : b = 1 - a := by
    exact (eq_sub_iff_add_eq).2 (by simpa [add_comm] using hab)
  rw [hb']
  ring
