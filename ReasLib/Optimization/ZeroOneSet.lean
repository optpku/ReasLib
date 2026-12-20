/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.MixedZeroOne
public import ReasLib.Optimization.IntegerProgramming.ZeroOne

/-!
# Binary solutions of real linear inequalities

The set `zeroOneSet A b` consists of real vectors whose coordinates are
zero or one and satisfy `A x ≤ b` componentwise. The module identifies
membership with feasibility in a mixed binary and continuous linear set
whose continuous block has dimension zero.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 2.14.
-/

open scoped Matrix
open ReasLib.Optimization.IntegerProgramming

@[expose] public section

/-- The real matrix-defined feasible set whose points are binary vectors satisfying `A x ≤ b`. -/
def zeroOneSet
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | is_zero_one_vector x ∧ A.mulVec x ≤ b}

/-- A point belongs to `zeroOneSet A b` exactly when it is binary and satisfies `A x ≤ b`. -/
theorem mem_zeroOneSet_iff
    {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {x : Fin n → ℝ} :
    x ∈ zeroOneSet A b ↔ is_zero_one_vector x ∧ A.mulVec x ≤ b := by
  rfl

/-- Membership in `zeroOneSet A b` is equivalent to membership in the mixed `0,1` linear set with
empty continuous block. -/
theorem mem_zeroOneSet_iff_mem_mixedZeroOneLinearSet
    {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {x : Fin n → ℝ} :
    x ∈ zeroOneSet A b ↔
      (x, fun i ↦ Fin.elim0 i) ∈ mixedZeroOneLinearSet A (0 : Matrix (Fin m) (Fin 0) ℝ) b := by
  rw [mem_zeroOneSet_iff, mem_mixedZeroOneLinearSet_iff]
  constructor
  · rintro ⟨hx, hA⟩
    refine ⟨?_, is_zero_one_vector_iff.mp hx, ?_⟩
    · simpa only [Matrix.zero_mulVec, add_zero] using hA
    · intro i
      exact Fin.elim0 i
  · rintro ⟨hA, hx, -⟩
    refine ⟨is_zero_one_vector_iff.mpr hx, ?_⟩
    simpa only [Matrix.zero_mulVec, add_zero] using hA

end
