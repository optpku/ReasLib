/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.PSeries

/-!
# Summability of reciprocal squares

The series with terms `1 / (n + 1)^2` is summable over the natural numbers.
The result specializes Mathlib's p-series criterion to exponent two and shifts
the index so the denominators begin at one.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

/-- The series of reciprocal squares of the positive integers is summable. -/
public theorem one_div_nat_sq_summable_from_one :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
  -- The owner result is the `p`-series theorem at exponent `2`.
  have hpow : 1 < (2 : ℕ) := by
    decide
  have hsummable : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr hpow
  -- Shifting the summation index from `0` to `1` matches the textbook series.
  simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using
    (summable_nat_add_iff 1).2 hsummable
