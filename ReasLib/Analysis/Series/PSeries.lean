module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.PSeries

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
