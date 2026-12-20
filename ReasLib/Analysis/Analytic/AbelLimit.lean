/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Abel limits of centered real power series

If the series at an endpoint of `(a - R, a + R)` is summable, the sum of the
power series centered at `a` tends to that endpoint sum from inside the
interval. The theorem `Real.abel_tendsto_tsum_centered` gives this conclusion
at either endpoint for `R > 0`.

The affine changes of variable `(x - a) / R` and `(a - x) / R` send the
respective one-sided limits to a limit at one from below, where Abel's theorem
applies.

## References

* Terence Tao, *Analysis II*, Section 4.3.
-/

open scoped BigOperators

/-- For a positive radius, the right-endpoint affine normalization tends to one from below as its argument approaches the right endpoint within the centered interval. -/
public theorem Real.tendsto_affineToUnit_right {a R : ℝ}
    (hRpos : 0 < R) :
    Filter.Tendsto (fun x : ℝ => (x - a) / R)
      (nhdsWithin (a + R) (Set.Ioo (a - R) (a + R)))
      (nhdsWithin 1 (Set.Iio 1)) := by
  have hcont : ContinuousWithinAt (fun x : ℝ => (x - a) / R)
      (Set.Ioo (a - R) (a + R)) (a + R) := by
    exact ((continuous_id.sub continuous_const).div_const R).continuousWithinAt
  have hmaps : Set.MapsTo (fun x : ℝ => (x - a) / R)
      (Set.Ioo (a - R) (a + R)) (Set.Iio 1) := by
    intro x hx
    have hxsub : x - a < R := by
      linarith [hx.2]
    exact (div_lt_iff₀ hRpos).2 (by simpa using hxsub)
  simpa [hRpos.ne'] using hcont.tendsto_nhdsWithin hmaps

/-- For a positive radius, the reflected left-endpoint affine normalization tends to one from below as its argument approaches the left endpoint within the centered interval. -/
public theorem Real.tendsto_affineToUnit_left {a R : ℝ}
    (hRpos : 0 < R) :
    Filter.Tendsto (fun x : ℝ => (a - x) / R)
      (nhdsWithin (a - R) (Set.Ioo (a - R) (a + R)))
      (nhdsWithin 1 (Set.Iio 1)) := by
  have hcont : ContinuousWithinAt (fun x : ℝ => (a - x) / R)
      (Set.Ioo (a - R) (a + R)) (a - R) := by
    exact ((continuous_const.sub continuous_id).div_const R).continuousWithinAt
  have hmaps : Set.MapsTo (fun x : ℝ => (a - x) / R)
      (Set.Ioo (a - R) (a + R)) (Set.Iio 1) := by
    intro x hx
    have hxsub : a - x < R := by
      linarith [hx.1]
    exact (div_lt_iff₀ hRpos).2 (by simpa using hxsub)
  simpa [hRpos.ne'] using hcont.tendsto_nhdsWithin hmaps

/-- A centered real power series with a summable endpoint series tends to that endpoint sum from inside the centered interval, at either endpoint of a positive radius. -/
public theorem Real.abel_tendsto_tsum_centered {a R : ℝ}
    (c : ℕ → ℝ)
    (hRpos : 0 < R) :
    (Summable (fun n : ℕ => c n * R ^ n) →
      Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, c n * (x - a) ^ n)
        (nhdsWithin (a + R) (Set.Ioo (a - R) (a + R)))
        (nhds (∑' n : ℕ, c n * R ^ n))) ∧
    (Summable (fun n : ℕ => c n * (-R) ^ n) →
      Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, c n * (x - a) ^ n)
        (nhdsWithin (a - R) (Set.Ioo (a - R) (a + R)))
        (nhds (∑' n : ℕ, c n * (-R) ^ n))) := by
  constructor
  · intro hSummableRight
    let d : ℕ → ℝ := fun n => c n * R ^ n
    have hd :
        Filter.Tendsto
          (fun n : ℕ => ∑ i ∈ Finset.range n, d i)
          Filter.atTop
          (nhds (∑' n : ℕ, d n)) :=
      hSummableRight.hasSum.tendsto_sum_nat
    have hAbel :
        Filter.Tendsto (fun y : ℝ => ∑' n : ℕ, d n * y ^ n)
          (nhdsWithin 1 (Set.Iio 1))
          (nhds (∑' n : ℕ, d n)) :=
      Real.tendsto_tsum_powerSeries_nhdsWithin_lt hd
    have hComp :
        Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, d n * (((x - a) / R) ^ n))
          (nhdsWithin (a + R) (Set.Ioo (a - R) (a + R)))
          (nhds (∑' n : ℕ, d n)) :=
      hAbel.comp (Real.tendsto_affineToUnit_right (a := a) (R := R) hRpos)
    have hRewriteFun :
        (fun x : ℝ => ∑' n : ℕ, d n * (((x - a) / R) ^ n))
          = (fun x : ℝ => ∑' n : ℕ, c n * (x - a) ^ n) := by
      funext x
      apply tsum_congr
      intro n
      dsimp [d]
      rw [mul_assoc, ← mul_pow]
      congr 1
      field_simp [hRpos.ne']
    simpa [d, hRewriteFun] using hComp
  · intro hSummableLeft
    let d : ℕ → ℝ := fun n => c n * (-R) ^ n
    have hd :
        Filter.Tendsto
          (fun n : ℕ => ∑ i ∈ Finset.range n, d i)
          Filter.atTop
          (nhds (∑' n : ℕ, d n)) :=
      hSummableLeft.hasSum.tendsto_sum_nat
    have hAbel :
        Filter.Tendsto (fun y : ℝ => ∑' n : ℕ, d n * y ^ n)
          (nhdsWithin 1 (Set.Iio 1))
          (nhds (∑' n : ℕ, d n)) :=
      Real.tendsto_tsum_powerSeries_nhdsWithin_lt hd
    have hComp :
        Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, d n * (((a - x) / R) ^ n))
          (nhdsWithin (a - R) (Set.Ioo (a - R) (a + R)))
          (nhds (∑' n : ℕ, d n)) :=
      hAbel.comp (Real.tendsto_affineToUnit_left (a := a) (R := R) hRpos)
    have hRewriteFun :
        (fun x : ℝ => ∑' n : ℕ, d n * (((a - x) / R) ^ n))
          = (fun x : ℝ => ∑' n : ℕ, c n * (x - a) ^ n) := by
      funext x
      apply tsum_congr
      intro n
      dsimp [d]
      rw [mul_assoc, ← mul_pow]
      have hscale : (-R) * ((a - x) / R) = x - a := by
        field_simp [hRpos.ne']
        ring
      rw [hscale]
    simpa [d, hRewriteFun] using hComp

