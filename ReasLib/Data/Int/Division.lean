/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

/-!
# Bounds for Euclidean division of integers

For a positive divisor `g`, the multiples of `g` at an integer's Euclidean
quotient and its successor bound the dividend and the dividend plus one,
respectively. These bounds follow because the remainder lies between zero
and `g - 1`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 5.1.
-/

public section

namespace Int

/-- For a positive natural divisor `g`, an integer is at least `g` times its Euclidean
quotient by `g`, and its successor is at most `g` times the successor of that quotient. -/
theorem mul_ediv_bounds
    {g : ℕ}
    (hg : 0 < g)
    (π0 : ℤ) :
    ((g : ℤ) * (π0 / g) ≤ π0) ∧ (π0 + 1 ≤ (g : ℤ) * (π0 / g + 1)) := by
  have hg_pos : (0 : ℤ) < g := by
    exact_mod_cast hg
  have hg_ne : (g : ℤ) ≠ 0 := by
    omega
  have hrem_nonneg : 0 ≤ π0 % g := Int.emod_nonneg _ hg_ne
  have hrem_lt : π0 % g < g := Int.emod_lt_of_pos _ hg_pos
  constructor
  · -- The remainder term is nonnegative, so removing it can only decrease the value.
    calc
      (g : ℤ) * (π0 / g) ≤ (g : ℤ) * (π0 / g) + π0 % g := by
        omega
      _ = π0 := by
        simpa using (Int.mul_ediv_add_emod π0 (g : ℤ))
  · -- The remainder is strictly smaller than `g`, so adding one still fits in the next block.
    have hstep : π0 % g + 1 ≤ g := by
      omega
    have hdecomp : (g : ℤ) * (π0 / g) + π0 % g = π0 := by
      simpa using (Int.mul_ediv_add_emod π0 (g : ℤ))
    have hbound : π0 + 1 ≤ (g : ℤ) * (π0 / g) + g := by
      omega
    calc
      π0 + 1 ≤ (g : ℤ) * (π0 / g) + g := hbound
      _ = (g : ℤ) * (π0 / g + 1) := by
        rw [Int.mul_add, Int.mul_one]

end Int
