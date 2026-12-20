/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import ReasLib.InformationTheory.EncodingSize

/-!
# Exponential bounds from rational encoding size

If a positive rational number has binary encoding size at most `L`, then
its real value is strictly between `exp (-L)` and `exp L`. The encoding
bound controls the bit lengths of the numerator and denominator
separately, and comparison of powers of two with the exponential gives
the two strict inequalities.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.5.
-/

public section

namespace EncodingSize

/-- A positive rational contributes at least one binary digit from its
positive numerator, one from its positive denominator, and one sign bit to
`EncodingSize.rational`. -/
private lemma three_le_encodingSize_rational_of_pos
    {q : ℚ} (hq : 0 < q) :
    3 ≤ EncodingSize.rational q := by
  -- A positive rational has positive numerator and denominator, so each size term contributes.
  rw [EncodingSize.rational_eq]
  have hnum : 0 < q.num.natAbs := by
    exact Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hsnum : 1 ≤ Nat.size q.num.natAbs := Nat.succ_le_of_lt (Nat.size_pos.mpr hnum)
  have hsden : 1 ≤ Nat.size q.den := Nat.succ_le_of_lt (Nat.size_pos.mpr q.pos)
  omega

/-- Every positive binary power is strictly smaller than the matching
exponential bound `exp L`. -/
private lemma twoPowLtExpOfPos {L : ℕ} (hL : 0 < L) :
    (2 : ℝ) ^ L < Real.exp L := by
  -- Compare powers using the strict base inequality `2 < exp 1`.
  have htwo_lt_exp_one : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  calc
    (2 : ℝ) ^ L < (Real.exp 1) ^ L := by
      exact pow_lt_pow_left₀ htwo_lt_exp_one (by positivity) hL.ne'
    _ = Real.exp L := by
      rw [← Real.exp_nat_mul 1 L, mul_one]

/-- A positive rational with encoding size at most `L` has positive
cutoff length, and each of its numerator and denominator bit lengths is bounded by `L`. -/
private lemma positiveRat_sizeBounds_of_encodingSize_le
    {q : ℚ} {L : ℕ}
    (hq : 0 < q)
    (hL : EncodingSize.rational q ≤ L) :
    0 < L ∧ Nat.size q.num.natAbs ≤ L ∧ Nat.size q.den ≤ L := by
  -- The total encoding budget bounds each size term separately and is itself positive.
  have hthree : 3 ≤ EncodingSize.rational q := three_le_encodingSize_rational_of_pos hq
  rw [EncodingSize.rational_eq] at hL
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- A positive rational with encoding size at most `L` is bounded above
by `exp L`. -/
private lemma positiveRat_upperExpBound_of_encodingSize_le
    {q : ℚ} {L : ℕ}
    (hq : 0 < q)
    (hL : EncodingSize.rational q ≤ L) :
    (q : ℝ) < Real.exp L := by
  -- Rewrite `q` as numerator over denominator and bound the numerator by `2 ^ L`.
  rcases positiveRat_sizeBounds_of_encodingSize_le hq hL with ⟨hLpos, hnum_size, hden_size⟩
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hnum_natAbs_lt : q.num.natAbs < 2 ^ L := (Nat.size_le.mp hnum_size)
  have hnum_eq : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hq_eq : (q : ℝ) = (q.num : ℝ) / q.den := by
    exact_mod_cast (Rat.num_div_den q).symm
  have hnum_nonneg : 0 ≤ (q.num : ℝ) := by
    exact_mod_cast hnum_pos.le
  have hdiv_le_num : (q.num : ℝ) / q.den ≤ q.num := by
    have hden_pos : (0 : ℝ) < q.den := by
      exact_mod_cast q.pos
    have hden_ge_one : (1 : ℝ) ≤ q.den := by
      exact_mod_cast q.pos
    simpa using div_le_self hnum_nonneg hden_ge_one
  have hnum_lt_pow : (q.num : ℝ) < (2 : ℝ) ^ L := by
    have : (q.num : ℝ) = q.num.natAbs := by
      exact congrArg (fun z : ℤ ↦ (z : ℝ)) hnum_eq.symm
    rw [this]
    exact_mod_cast hnum_natAbs_lt
  calc
    (q : ℝ) = (q.num : ℝ) / q.den := hq_eq
    _ ≤ q.num := hdiv_le_num
    _ < (2 : ℝ) ^ L := hnum_lt_pow
    _ < Real.exp L := twoPowLtExpOfPos hLpos

/-- The reciprocal of `2 ^ L` still dominates `exp (-L)`. -/
private lemma expNegLtInvTwoPowOfPos {L : ℕ} (hL : 0 < L) :
    Real.exp (-(L : ℝ)) < ((2 : ℝ) ^ L)⁻¹ := by
  -- Inversion reverses the upper exponential bound on `2 ^ L`.
  have hpow : (2 : ℝ) ^ L < Real.exp L := twoPowLtExpOfPos hL
  have hpow_pos : 0 < (2 : ℝ) ^ L := by positivity
  have hinv : (Real.exp L)⁻¹ < ((2 : ℝ) ^ L)⁻¹ := by
    simpa [one_div] using one_div_lt_one_div_of_lt hpow_pos hpow
  simpa [Real.exp_neg, one_div] using hinv

/-- A positive rational with encoding size at most `L` is bounded below
by `exp (-L)`. -/
private lemma positiveRat_lowerExpBound_of_encodingSize_le
    {q : ℚ} {L : ℕ}
    (hq : 0 < q)
    (hL : EncodingSize.rational q ≤ L) :
    Real.exp (-(L : ℝ)) < (q : ℝ) := by
  -- A positive rational is at least the reciprocal of its denominator.
  rcases positiveRat_sizeBounds_of_encodingSize_le hq hL with ⟨hLpos, _hnum_size, hden_size⟩
  have hq_eq : (q : ℝ) = (q.num : ℝ) / q.den := by
    exact_mod_cast (Rat.num_div_den q).symm
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hnum_ge_one : (1 : ℝ) ≤ q.num := by
    exact_mod_cast hnum_pos
  have hden_pos : (0 : ℝ) < q.den := by
    exact_mod_cast q.pos
  have hden_lt_pow : (q.den : ℝ) < (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.size_le.mp hden_size)
  have hinv_lt : ((2 : ℝ) ^ L)⁻¹ < (q.den : ℝ)⁻¹ := by
    simpa [one_div] using one_div_lt_one_div_of_lt hden_pos hden_lt_pow
  have hden_inv_le : (q.den : ℝ)⁻¹ ≤ (q.num : ℝ) / q.den := by
    have hden_inv_nonneg : 0 ≤ (q.den : ℝ)⁻¹ := by positivity
    simpa [div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_right hnum_ge_one hden_inv_nonneg
  calc
    Real.exp (-(L : ℝ)) < ((2 : ℝ) ^ L)⁻¹ := expNegLtInvTwoPowOfPos hLpos
    _ < (q.den : ℝ)⁻¹ := hinv_lt
    _ ≤ (q.num : ℝ) / q.den := hden_inv_le
    _ = (q : ℝ) := hq_eq.symm

/-- A positive rational whose encoding size is bounded by `L` lies
between the two exponential barriers `exp (-L)` and `exp L`. -/
theorem exp_bounds_of_rational_le
    {q : ℚ} {L : ℕ}
    (hq : 0 < q)
    (hL : EncodingSize.rational q ≤ L) :
    Real.exp (-(L : ℝ)) < (q : ℝ) ∧ (q : ℝ) < Real.exp L := by
  -- Combine the separate lower and upper exponential barriers.
  exact ⟨positiveRat_lowerExpBound_of_encodingSize_le hq hL,
    positiveRat_upperExpBound_of_encodingSize_le hq hL⟩

end EncodingSize
