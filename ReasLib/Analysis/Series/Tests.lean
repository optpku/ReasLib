/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import ReasLib.Analysis.Series.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convergence tests and examples for real series

This module evaluates geometric series for ratios of absolute value less
than one, including a finite-sum formula for ratio one half. It gives the
divergence of the harmonic series and characterizes convergence of
`p`-series by `p > 1`.

The ratio test gives convergence when the limit of the absolute
successive-term ratios is less than one and divergence when it exceeds
one. The examples include reciprocal-square comparison and absolute
convergence of the series with terms `2^n / n!`.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 2, Section 2.5.
-/

namespace ReasLib

open BigOperators
open scoped BigOperators Topology

variable {α : Type*}

/-- For a real number `r` with `-1 < r < 1`, the geometric
series `∑_{n=0}^{∞} r^n` converges and its sum equals `1 / (1 - r)`. -/
public lemma geometric_series_sum {r : ℝ} (h₁ : -1 < r) (h₂ : r < 1) :
    Summable (fun n : ℕ => r ^ n) ∧ tsum (fun n => r ^ n) = 1 / (1 - r) := by
  have hnorm : ‖r‖ < 1 := by
    have habs : |r| < 1 := abs_lt.mpr ⟨h₁, h₂⟩
    simpa [Real.norm_eq_abs] using habs
  have hs : Summable (fun n : ℕ => r ^ n) :=
    (summable_geometric_iff_norm_lt_one).2 hnorm
  have hsum : tsum (fun n : ℕ => r ^ n) = (1 - r)⁻¹ :=
    tsum_geometric_of_norm_lt_one hnorm
  constructor
  · exact hs
  · simpa [one_div] using hsum

/-- A closed form for the partial sums of the geometric series with ratio `1/2`. -/
public lemma geometric_half_partial_sum_closed_form (k : ℕ) :
    partialSumsFromOne (fun n : ℕ => (1 / 2 : ℝ) ^ n) k =
      1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
      simp [partialSumsFromOne_eq_sum_range_succ]
  | succ k ih =>
      have hsum := partialSumsFromOne_eq_sum_range_succ (fun n : ℕ => (1 / 2 : ℝ) ^ n) (Nat.succ k)
      have hsum_prev :=
        partialSumsFromOne_eq_sum_range_succ (fun n : ℕ => (1 / 2 : ℝ) ^ n) k
      calc
        partialSumsFromOne (fun n : ℕ => (1 / 2 : ℝ) ^ n) (Nat.succ k)
            = (Finset.range (Nat.succ k)).sum (fun n => (1 / 2 : ℝ) ^ (n + 1)) := hsum
        _ = (Finset.range k).sum (fun n => (1 / 2 : ℝ) ^ (n + 1)) +
              (1 / 2 : ℝ) ^ (k + 1) := by
              simp [Finset.sum_range_succ]
        _ = partialSumsFromOne (fun n : ℕ => (1 / 2 : ℝ) ^ n) k +
              (1 / 2 : ℝ) ^ (k + 1) := by
              rw [hsum_prev]
        _ = (1 - (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ (k + 1) := by
              rw [ih]
        _ = 1 - (1 / 2 : ℝ) ^ (k + 1) := by ring

public lemma geometric_half_partial_sum_closed_form_inv (k : ℕ) :
    partialSumsFromOne (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) k =
      1 - ((2 : ℝ) ^ k)⁻¹ := by
  simpa [one_div, inv_pow] using (geometric_half_partial_sum_closed_form k)

/-- The geometric series `∑_{n=1}^{∞} (1/2)^n` converges to `1`.
For each `k ≥ 1`, the partial sum satisfies
`∑_{n=1}^k (1/2)^n + (1/2)^k = 1`, so the sequence of partial sums tends to `1`. -/
public lemma geometric_half_partial_sum_eq (k : ℕ) (hk : 1 ≤ k) :
    partialSumsFromOne (fun n : ℕ => (1 / 2 : ℝ) ^ n) k + (1 / 2 : ℝ) ^ k = 1 := by
  have hk0 : 0 < k := (Nat.succ_le_iff).mp hk
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
  calc
    partialSumsFromOne (fun n : ℕ => (1 / 2 : ℝ) ^ n) (Nat.succ k₀) +
        (1 / 2 : ℝ) ^ (Nat.succ k₀)
        = (1 - (1 / 2 : ℝ) ^ (Nat.succ k₀)) + (1 / 2 : ℝ) ^ (Nat.succ k₀) := by
            rw [geometric_half_partial_sum_closed_form]
    _ = 1 := by ring

/-- Consequently, the series `∑_{n=1}^{∞} (1/2)^n` converges and
its sum equals `1`. -/
public lemma geometric_half_series_converges :
    SeriesConvergesTo (fun n : ℕ => (1 / 2 : ℝ) ^ n) (1 : ℝ) := by
  have hsum : HasSum (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) (2 : ℝ) := by
    have hlt : |(2 : ℝ)⁻¹| < 1 := by norm_num
    have h :
        HasSum (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) ((1 - (2 : ℝ)⁻¹)⁻¹) :=
      hasSum_geometric_of_abs_lt_one hlt
    have hval : (1 - (2 : ℝ)⁻¹)⁻¹ = (2 : ℝ) := by norm_num
    simpa [one_div, inv_pow, hval] using h
  have hshift :
      HasSum (fun n : ℕ => ((2 : ℝ) ^ (n + 1))⁻¹) (1 : ℝ) := by
    have := hsum.mul_left ((2 : ℝ)⁻¹)
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc, inv_pow, one_div] using this
  simpa [SeriesConvergesTo, one_div, inv_pow] using hshift

/-- If `|r| ≥ 1`, then `‖r‖` is not less than `1`. -/
public lemma abs_ge_one_not_norm_lt_one {r : ℝ} (h : 1 ≤ |r|) : ¬ (‖r‖ < 1) := by
  have h' : ¬ |r| < 1 := not_lt_of_ge h
  intro hnorm
  exact h' (by simpa [Real.norm_eq_abs] using hnorm)

/-- If `r ≥ 1` or `r ≤ -1`, the geometric series
`∑_{n=0}^{∞} r^n` diverges since the terms have absolute value at least `1` and
do not tend to zero. -/
public lemma geometric_series_diverges_of_abs_ge_one {r : ℝ} (h : 1 ≤ |r|) :
    ¬ Summable (fun n : ℕ => r ^ n) := by
  intro hsum
  have hnorm : ‖r‖ < 1 :=
    (summable_geometric_iff_norm_lt_one).1 hsum
  exact (abs_ge_one_not_norm_lt_one h) hnorm

/-- A shifted tail of the harmonic series is not summable. -/
public lemma harmonic_shift_not_summable :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / (↑n + 1 + 1)) := by
  intro hsum
  have hbase : ¬ Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    Real.not_summable_one_div_natCast
  have hsum' : Summable (fun n : ℕ => (1 : ℝ) / (n + 2)) := by
    have h2 : (1 : ℝ) + 1 = (2 : ℝ) := by norm_num
    simpa [h2, add_assoc, add_left_comm, add_comm] using hsum
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (k := 2) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))).1
      (by
        simpa [Nat.cast_add] using hsum')
  exact hbase h

/-- The harmonic series `∑_{n=1}^{∞} 1/n` diverges even though
its terms tend to `0`. Grouping the terms in blocks of length `2^{k-1}` shows
that the partial sums `s_{2^k}` satisfy `s_{2^k} ≥ 1 + k/2`, which is
unbounded by the Archimedean property; hence the whole sequence of partial
sums is unbounded and the series diverges. -/
public lemma harmonic_series_diverges :
    SeriesDivergent (fun n : ℕ => (1 : ℝ) / (n + 1)) := by
  simpa [SeriesDivergent, SeriesConvergent, Nat.cast_add, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc, one_div] using harmonic_shift_not_summable

/-- For `p ∈ ℝ`, the series
`∑_{n=1}^{∞} 1 / n^p` converges if and only if `p > 1`. -/
public lemma p_series_converges_iff (p : ℝ) :
    SeriesConvergent (fun n => 1 / (Nat.succ n : ℝ) ^ p) ↔ 1 < p := by
  have hshift :
      SeriesConvergent (fun n => 1 / (Nat.succ n : ℝ) ^ p) ↔
        Summable (fun n : ℕ => 1 / (n : ℝ) ^ p) := by
    calc
      SeriesConvergent (fun n => 1 / (Nat.succ n : ℝ) ^ p)
          ↔ Summable (fun n : ℕ => 1 / ((Nat.succ (n + 1) : ℝ) ^ p)) := by rfl
      _ ↔ Summable (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ p) := by
            simp [Nat.succ_eq_add_one, Nat.cast_add, add_comm, add_left_comm]
      _ ↔ Summable (fun n : ℕ => 1 / (n : ℝ) ^ p) := by
            simpa using
              (summable_nat_add_iff (k := 2) (f := fun n : ℕ => 1 / (n : ℝ) ^ p))
  have hps : Summable (fun n : ℕ => 1 / (n : ℝ) ^ p) ↔ 1 < p :=
    Real.summable_one_div_nat_rpow (p := p)
  exact hshift.trans hps

/-- The series `∑_{n=1}^{∞} 1 / (n^2 + 1)` converges, for instance
by comparison with the $p$-series `∑_{n=1}^{∞} 1 / n^2`. -/
public lemma series_convergent_one_div_sq_add_one :
    SeriesConvergent (fun n : ℕ => 1 / ((n : ℝ) ^ 2 + 1)) := by
  -- drop the first term and compare the tail with the convergent $p$-series `p = 2`
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℕ)) :=
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  have hshift :
      Summable (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ)) :=
    (summable_nat_add_iff (k := 2)
          (f := fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℕ))).2 hsum
  have h_major : SeriesConvergent (fun n : ℕ => 1 / (Nat.succ n : ℝ) ^ (2 : ℕ)) := by
    simpa [SeriesConvergent, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_two,
      Nat.cast_one, add_comm, add_left_comm, add_assoc] using hshift
  have hxy :
      ∀ n, 0 ≤ 1 / ((Nat.succ n : ℝ) ^ 2 + 1) ∧
        1 / ((Nat.succ n : ℝ) ^ 2 + 1) ≤ 1 / (Nat.succ n : ℝ) ^ 2 := by
    intro n
    have hpos : 0 < (Nat.succ n : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hsqpos : 0 < (Nat.succ n : ℝ) ^ 2 := by
      have := pow_pos hpos (2 : ℕ)
      simpa using this
    have hle : (Nat.succ n : ℝ) ^ 2 ≤ (Nat.succ n : ℝ) ^ 2 + 1 := by linarith
    have hden_nonneg : 0 ≤ (Nat.succ n : ℝ) ^ 2 + 1 := by
      have hsq_nonneg : 0 ≤ (Nat.succ n : ℝ) ^ 2 := sq_nonneg _
      linarith
    constructor
    · exact one_div_nonneg.mpr hden_nonneg
    · exact one_div_le_one_div_of_le hsqpos hle
  have h_tail :
      SeriesConvergent (fun n : ℕ => 1 / ((Nat.succ n : ℝ) ^ 2 + 1)) :=
    series_convergent_of_le hxy h_major
  -- convergence is unchanged by discarding the first term
  refine
    (series_convergent_iff_convergent_tail
        (x := fun n : ℕ => 1 / ((n : ℝ) ^ 2 + 1)) (M := 2)).2 ?_
  simpa [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_comm, add_left_comm,
    add_assoc] using h_tail

/-- Let `∑_{n=1}^{∞} x n` be a real series with
`x n ≠ 0` for all `n`, and suppose the limit
`L = lim_{n→∞} |x (n+1)| / |x n|` exists. (i) If `L < 1`, the series converges
absolutely. (ii) If `L > 1`, the series diverges. -/
public lemma ratio_test_converges {x : ℕ → ℝ} (hx : ∀ n, x n ≠ 0) {L : ℝ}
    (hlim : Filter.Tendsto (fun n => |x (n + 1)| / |x n|) Filter.atTop (𝓝 L))
    (hL : L < 1) :
    SeriesAbsolutelyConvergent x := by
  have hshift :
      Filter.Tendsto (fun n => |x (n + 2)| / |x (n + 1)|) Filter.atTop (𝓝 L) :=
    (Filter.tendsto_add_atTop_iff_nat
        (f := fun n => |x (n + 1)| / |x n|) (l := 𝓝 L) 1).2 hlim
  have hnonzero :
      ∀ᶠ n in Filter.atTop, ‖x (n + 1)‖ ≠ (0 : ℝ) :=
    by
      refine Filter.Eventually.of_forall ?_
      intro n
      have hx' : x (n + 1) ≠ 0 := hx (n + 1)
      simpa [Real.norm_eq_abs] using hx'
  have hlim' :
      Filter.Tendsto
        (fun n =>
          ‖(fun n => ‖x (n + 1)‖) (n + 1)‖ /
            ‖(fun n => ‖x (n + 1)‖) n‖)
        Filter.atTop (𝓝 L) := by
    simpa [Real.norm_eq_abs, add_comm, add_left_comm, add_assoc] using hshift
  have hsum :
      Summable (fun n => ‖x (n + 1)‖) :=
    summable_of_ratio_test_tendsto_lt_one (α := ℝ)
      (f := fun n => ‖x (n + 1)‖) hL hnonzero hlim'
  exact (seriesConvergent_iff_summable (x := fun n => (‖x n‖ : ℝ))).2 hsum

public lemma ratio_test_diverges {x : ℕ → ℝ} (_hx : ∀ n, x n ≠ 0) {L : ℝ}
    (hlim : Filter.Tendsto (fun n => |x (n + 1)| / |x n|) Filter.atTop (𝓝 L))
    (hL : 1 < L) :
    SeriesDivergent x := by
  have hshift :
      Filter.Tendsto (fun n => |x (n + 2)| / |x (n + 1)|) Filter.atTop (𝓝 L) :=
    (Filter.tendsto_add_atTop_iff_nat
        (f := fun n => |x (n + 1)| / |x n|) (l := 𝓝 L) 1).2 hlim
  have hsum :
      ¬ Summable (fun n => x (n + 1)) :=
    not_summable_of_ratio_test_tendsto_gt_one (α := ℝ)
      (f := fun n => x (n + 1)) hL
      (by
        simpa [Real.norm_eq_abs, add_comm, add_left_comm, add_assoc] using hshift)
  simpa [SeriesDivergent, SeriesConvergent] using hsum

/-- The base series with terms `2^n / n!` is summable. -/
public lemma summable_pow_div_factorial :
    Summable (fun n : ℕ => (2 : ℝ) ^ n / Nat.factorial n) := by
  simpa using (Real.summable_pow_div_factorial 2)

/-- Shifting the index preserves summability for `2^n / n!`. -/
public lemma summable_shift_pow_div_factorial :
    Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) / Nat.factorial (n + 1)) := by
  simpa using
    (summable_nat_add_iff (k := 1)
        (f := fun n : ℕ => (2 : ℝ) ^ n / Nat.factorial n)).2
      summable_pow_div_factorial

/-- The series of norms of the shifted terms is summable. -/
public lemma summable_norm_shift_pow_div_factorial :
    Summable (fun n : ℕ => ‖(2 : ℝ) ^ (n + 1) / Nat.factorial (n + 1)‖) := by
  simpa only [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Nat.abs_cast] using summable_shift_pow_div_factorial

/-- The series `∑_{n=1}^{∞} 2^n / n!` converges absolutely.
The ratio of successive terms tends to `0`, so the ratio test applies. -/
public lemma series_abs_convergent_two_pow_div_factorial :
    SeriesAbsolutelyConvergent (fun n : ℕ => (2 : ℝ) ^ n / Nat.factorial n) := by
  simpa [SeriesAbsolutelyConvergent, SeriesConvergent] using
    summable_norm_shift_pow_div_factorial


end ReasLib
