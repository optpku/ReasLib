/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum

/-!
# Superlinear error bounds

`HasEventuallySuperlinearErrorBound` bounds the next error by a constant times the product
of the current error and a lagged error. At zero lag the recurrence is quadratic. For
nonnegative errors and a positive coefficient, repeated squaring bounds the scaled error
after any number of steps. A base-two logarithmic threshold gives a sufficient number
of steps to reach a positive tolerance.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 1.
-/

@[expose] public section

variable {r : ℕ → ℝ}

/-- An error sequence has an eventual superlinear bound with lag `lag` from index `N` onward if
the estimate
`r_{k+1} ≤ c * r_k * r_{k-lag}`
holds for every `k ≥ N`, with `N` chosen large enough that the lagged term is available. -/
def HasEventuallySuperlinearErrorBound
    (r : ℕ → ℝ) (lag : ℕ) (c : ℝ) (N : ℕ) : Prop :=
  lag ≤ N ∧ ∀ ⦃k : ℕ⦄, N ≤ k → r (k + 1) ≤ c * r k * r (k - lag)

namespace HasEventuallySuperlinearErrorBound

variable {c : ℝ}

/-- The starting index `N` is large enough that the lagged term `r (k - lag)` is available. -/
theorem lag_le
    {lag N : ℕ}
    (h : HasEventuallySuperlinearErrorBound r lag c N) :
    lag ≤ N :=
  h.1

/-- The lagged recurrence estimate holds at every index `k ≥ N`. -/
theorem bound
    {lag N : ℕ}
    (h : HasEventuallySuperlinearErrorBound r lag c N) :
    ∀ ⦃k : ℕ⦄, N ≤ k → r (k + 1) ≤ c * r k * r (k - lag) :=
  h.2

/-- At zero lag and starting index zero, the recurrence gives the quadratic bound
`r (k + 1) ≤ c * (r k)^2` at every index. -/
-- Proof sketch: specialize `HasEventuallySuperlinearErrorBound.bound` to `lag = 0` and `N = 0`,
-- then simplify `r (k - 0)` to `r k`.
theorem quadratic_bound
    (h : HasEventuallySuperlinearErrorBound r 0 c 0)
    (k : ℕ) :
    r (k + 1) ≤ c * (r k)^2 := by
  simpa [pow_two, Nat.sub_zero, mul_assoc] using h.bound (Nat.zero_le k)

/-- A pointwise quadratic recurrence gives the lagged recurrence with lag and starting index zero. -/
theorem of_quadratic_bound
    (h : ∀ k : ℕ, r (k + 1) ≤ c * (r k)^2) :
    HasEventuallySuperlinearErrorBound r 0 c 0 := by
  refine ⟨le_rfl, ?_⟩
  intro k _
  simpa [pow_two, Nat.sub_zero, mul_assoc] using h k

/-- At an index with `0 ≤ r k` and `c * r k ≤ 1 / 2`, the quadratic recurrence gives
the one-step estimate `r (k + 1) ≤ (1 / 2) * r k`. -/
-- Proof sketch: combine `quadratic_bound` with `c * r k ≤ 1 / 2`, rewrite
-- `c * (r k)^2` as `(c * r k) * r k`, and use `0 ≤ r k` to preserve the inequality after
-- multiplying by `r k`.
theorem linear_bound_of_mul_le_half
    (h : HasEventuallySuperlinearErrorBound r 0 c 0)
    {k : ℕ}
    (hrk : 0 ≤ r k)
    (hthreshold : c * r k ≤ (1 / 2 : ℝ)) :
    r (k + 1) ≤ (1 / 2 : ℝ) * r k := by
  refine (quadratic_bound h k).trans ?_
  have hmul := mul_le_mul_of_nonneg_right hthreshold hrk
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- Scaling a quadratic recurrence by its positive coefficient `c` gives the
repeated-squaring step `c * r (k + 1) ≤ (c * r k)^2`. -/
-- Proof sketch: multiply `quadratic_bound` by the positive factor `c` and regroup the product
-- into the square of the scaled quantity.
lemma scaled_quadratic_step
    (h : HasEventuallySuperlinearErrorBound r 0 c 0)
    (hc : 0 < c)
    (k : ℕ) :
    c * r (k + 1) ≤ (c * r k)^2 := by
  have hmul :=
    mul_le_mul_of_nonneg_left (quadratic_bound h k) (le_of_lt hc)
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- For nonnegative errors satisfying a quadratic recurrence with `c > 0`, the scaled error
at offset `j` from `k0` is bounded by `(c * r k0) ^ (2 ^ j)`. -/
-- Proof sketch: induct on the offset, apply `scaled_quadratic_step` at the current index, and
-- use monotonicity of squaring on nonnegative reals to square the induction hypothesis.
lemma scaled_tail_bound
    (h : HasEventuallySuperlinearErrorBound r 0 c 0)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k) (hc : 0 < c)
    (k0 j : ℕ) :
    c * r (k0 + j) ≤ (c * r k0) ^ (2 ^ j : ℕ) := by
  induction j with
  | zero =>
      -- At offset `0`, the claimed bound is exactly the identity `a ≤ a`.
      simp
  | succ j ih =>
      -- The recurrence turns the next scaled iterate into a square, and the induction
      -- hypothesis bounds the previous scaled iterate by the previous repeated square.
      have hstep := scaled_quadratic_step h hc (k0 + j)
      have hscaled_nonneg : 0 ≤ c * r (k0 + j) := by
        exact mul_nonneg (le_of_lt hc) (hr_nonneg (k0 + j))
      have hpow_nonneg : 0 ≤ (c * r k0) ^ (2 ^ j : ℕ) := by
        exact pow_nonneg (mul_nonneg (le_of_lt hc) (hr_nonneg k0)) _
      have hsquare :
          (c * r (k0 + j)) ^ 2 ≤ ((c * r k0) ^ (2 ^ j : ℕ)) ^ 2 := by
        exact (sq_le_sq₀ hscaled_nonneg hpow_nonneg).2 ih
      calc
        c * r (k0 + j.succ) = c * r ((k0 + j) + 1) := by
          rfl
        _ ≤ (c * r (k0 + j)) ^ 2 := hstep
        _ ≤ ((c * r k0) ^ (2 ^ j : ℕ)) ^ 2 := hsquare
        _ = (c * r k0) ^ (2 ^ j.succ : ℕ) := by
          rw [show (2 ^ j.succ : ℕ) = (2 ^ j : ℕ) * 2 by rw [pow_succ], pow_mul]

/-- For `a` and `b` strictly between zero and one, the base-two logarithm of
`log (1 / b) / log (1 / a)` is a sufficient lower bound on `j` for `a ^ (2 ^ j) ≤ b`. -/
-- Proof sketch: convert the `logb` inequality into a bound on the ratio of positive logarithms,
-- rewrite the resulting real power as the natural power `2 ^ j`, compare logarithms, and then
-- invert the positive quantities.
lemma scaled_pow_le_target_of_logb_bound
    {a b : ℝ} {j : ℕ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hj : Real.logb 2 (Real.log (1 / b) / Real.log (1 / a)) ≤ (j : ℝ)) :
    a ^ (2 ^ j : ℕ) ≤ b := by
  have hlog_a_pos : 0 < Real.log (1 / a) := by
    -- Since `0 < a < 1`, its reciprocal is larger than `1`, so its logarithm is positive.
    have h_inv : 1 < 1 / a := by
      rw [one_div]
      exact (one_lt_inv₀ ha0).2 ha1
    exact Real.log_pos h_inv
  have hlog_b_pos : 0 < Real.log (1 / b) := by
    -- The same reciprocal-log positivity applies to the target scale `b`.
    have h_inv : 1 < 1 / b := by
      rw [one_div]
      exact (one_lt_inv₀ hb0).2 hb1
    exact Real.log_pos h_inv
  have hratio_pos : 0 < Real.log (1 / b) / Real.log (1 / a) := by
    exact div_pos hlog_b_pos hlog_a_pos
  have hpow_real : Real.log (1 / b) / Real.log (1 / a) ≤ (2 : ℝ) ^ (j : ℝ) := by
    exact (Real.logb_le_iff_le_rpow (by norm_num) hratio_pos).1 hj
  have hmul : Real.log (1 / b) ≤ ((2 : ℝ) ^ (j : ℝ)) * Real.log (1 / a) := by
    exact (div_le_iff₀ hlog_a_pos).1 hpow_real
  have hpow_cast : ((2 : ℝ) ^ (j : ℝ)) = (2 ^ j : ℕ) := by
    rw [Real.rpow_natCast]
    norm_num [Nat.cast_pow]
  rw [hpow_cast] at hmul
  -- Compare the positive reciprocals using the logarithmic inequality.
  have hle_inv : 1 / b ≤ (1 / a) ^ (2 ^ j : ℕ) :=
    (Real.le_pow_iff_log_le (one_div_pos.mpr hb0) (one_div_pos.mpr ha0)).2 hmul
  have ha_pow_pos : 0 < a ^ (2 ^ j : ℕ) := by
    exact pow_pos ha0 _
  have hle_inv' : b⁻¹ ≤ (a ^ (2 ^ j : ℕ))⁻¹ := by
    simpa [one_div, inv_pow] using hle_inv
  exact (inv_le_inv₀ hb0 ha_pow_pos).1 hle_inv'

/-- For nonnegative errors satisfying a quadratic recurrence with `c > 0`, the error at
offset `j` from `k0` is bounded by `(1 / c) * (c * r k0) ^ (2 ^ j)`. -/
theorem quadratic_tail_bound
    (h : HasEventuallySuperlinearErrorBound r 0 c 0)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k) (hc : 0 < c)
    (k0 j : ℕ) :
    r (k0 + j) ≤ (1 / c) * (c * r k0) ^ (2 ^ j : ℕ) := by
  -- We first bound the scaled tail `c * r (k0 + j)` by repeated squaring and then divide by the
  -- positive constant `c`.
  simpa only [one_div] using (le_inv_mul_iff₀ hc).2 (scaled_tail_bound h hr_nonneg hc k0 j)

/-- For nonnegative errors satisfying a quadratic recurrence with `c > 0`, a base-two
logarithmic lower bound on `j` ensures `r (k0 + j) ≤ ε` when the initial scaled
error `c * r k0` and scaled tolerance `c * ε` are both strictly between zero and one. -/
theorem quadratic_tail_le_of_logb_bound
    (h : HasEventuallySuperlinearErrorBound r 0 c 0)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k) (hc : 0 < c)
    (k0 j : ℕ) (ε : ℝ)
    (hK0 : 0 < c * r k0) (hK1 : c * r k0 < 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / c))
    (hj :
      Real.logb 2 (Real.log (1 / (c * ε)) / Real.log (1 / (c * r k0))) ≤ (j : ℝ)) :
    r (k0 + j) ≤ ε := by
  -- Compare the repeated-squaring tail bound to the scaled tolerance.
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hε0 : 0 < ε := hε.1
  have hb0 : 0 < c * ε := by
    exact mul_pos hc hε0
  have hb1 : c * ε < 1 := by
    have hmul : c * ε < c * (1 / c) := by
      exact mul_lt_mul_of_pos_left hε.2 hc
    simpa only [one_div, mul_inv_cancel₀ hc0] using hmul
  have hpow_le :
      (c * r k0) ^ (2 ^ j : ℕ) ≤ c * ε := by
    exact scaled_pow_le_target_of_logb_bound hK0 hK1 hb0 hb1 hj
  have htail := quadratic_tail_bound h hr_nonneg hc k0 j
  have hfinal :
      (1 / c) * (c * r k0) ^ (2 ^ j : ℕ) ≤ ε := by
    -- Multiplying by `1 / c` preserves the inequality and collapses `((1 / c) * c)` to `1`.
    have hscaled :
        (1 / c) * (c * r k0) ^ (2 ^ j : ℕ) ≤ (1 / c) * (c * ε) := by
      exact mul_le_mul_of_nonneg_left hpow_le (one_div_pos.mpr hc).le
    simpa only [one_div, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul] using hscaled
  exact htail.trans hfinal

/-- A positive coefficient gives a zero-lag bound from index zero exactly when a positive
coefficient gives a quadratic recurrence at every index. -/
theorem exists_pos_quadratic_iff (r : ℕ → ℝ) :
    (∃ c : ℝ, 0 < c ∧ HasEventuallySuperlinearErrorBound r 0 c 0) ↔
      (∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, r (k + 1) ≤ c * (r k)^2) := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, h.quadratic_bound⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, of_quadratic_bound h⟩

end HasEventuallySuperlinearErrorBound
