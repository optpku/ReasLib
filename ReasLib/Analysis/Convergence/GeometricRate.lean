/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric rates for real sequences

A fixed-witness rate is a global one-sided bound on a sequence by a geometric factor.
With a nonnegative sequence and coefficient, this yields a big-O estimate. Geometric
bounds also give exponential majorants, convergence to zero under strict contraction,
and logarithmic iteration thresholds for reaching a prescribed tolerance.
-/

@[expose] public section

open Asymptotics Filter

/-- The real sequence `r` is bounded above by `c * (1 - q)^k` at every natural index `k`. -/
def HasGeometricRateOfConvergence (r : ℕ → ℝ) (q c : ℝ) : Prop :=
  ∀ k : ℕ, r k ≤ c * (1 - q) ^ k

/-- A real sequence has a linear rate if it admits a geometric upper bound with coefficient
`c > 0` and rate parameter `0 < q ≤ 1`. -/
def HasLinearRateOfConvergence (r : ℕ → ℝ) : Prop :=
  ∃ c > 0, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ HasGeometricRateOfConvergence r q c

/-- A linear rate is equivalent to the existence of a positive coefficient and a rate parameter
in `(0, 1]` giving a pointwise geometric bound. -/
theorem hasLinearRateOfConvergence_iff (r : ℕ → ℝ) :
    HasLinearRateOfConvergence r ↔
      ∃ c > 0, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ HasGeometricRateOfConvergence r q c :=
  Iff.rfl

namespace Real

/-- The geometric factor `(1 - q)^k` is dominated by the exponential
majorant `exp (-q k)` when `q ≤ 1`. -/
lemma one_sub_pow_le_exp_neg_mul
    {q : ℝ} (hq₁ : q ≤ 1) (k : ℕ) :
    (1 - q) ^ k ≤ Real.exp (-(q * (k : ℝ))) := by
  -- Reduce the comparison to the standard estimate `(1 - t / n)^n ≤ exp (-t)`.
  cases k with
  | zero =>
      simp
  | succ k =>
      have haux : q * ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hq₁ (Nat.cast_nonneg (k + 1) :
          (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      have hbase :=
        Real.one_sub_div_pow_le_exp_neg (n := k + 1) (t := q * ((k + 1 : ℕ) : ℝ)) haux
      have hdiv : q * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ)) = q := by
        exact mul_div_cancel_right₀ q (by positivity)
      -- Rewrite the normalized factor back to the original contraction parameter `q`.
      calc
        (1 - q) ^ (k + 1) =
            (1 - q * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ))) ^ (k + 1) := by
          rw [hdiv]
        _ ≤ Real.exp (-(q * ((k + 1 : ℕ) : ℝ))) := hbase

/-- A logarithmic lower bound on the iteration counter forces the
exponential majorant `c * exp (-q k)` at or below `ε` when `c`, `ε`, and `q` are positive. -/
lemma mul_exp_neg_mul_le_of_log_div_le
    {q c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hq₀ : 0 < q)
    {k : ℕ} (hk : Real.log (c / ε) / q ≤ (k : ℝ)) :
    c * Real.exp (-(q * (k : ℝ))) ≤ ε := by
  have hk' : Real.log (c / ε) ≤ q * (k : ℝ) := by
    -- Clear the positive denominator `q` to put the threshold in exponential form.
    have hk'' := (div_le_iff₀ hq₀).mp hk
    simpa [mul_comm] using hk''
  have hratio_pos : 0 < c / ε := by
    positivity
  have hratio : c / ε ≤ Real.exp (q * (k : ℝ)) := by
    -- Convert the logarithmic bound into a direct bound on `c / ε`.
    exact (Real.log_le_iff_le_exp hratio_pos).mp hk'
  have hce : c ≤ ε * Real.exp (q * (k : ℝ)) := by
    -- Restore the target scale by multiplying through by the positive tolerance `ε`.
    simpa [mul_comm] using (div_le_iff₀ hε).mp hratio
  have hexp_pos : 0 < Real.exp (q * (k : ℝ)) := Real.exp_pos _
  have hdiv : c / Real.exp (q * (k : ℝ)) ≤ ε := by
    -- Divide by the positive exponential term to recover the desired decay estimate.
    exact (div_le_iff₀ hexp_pos).2 hce
  simpa [Real.exp_neg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv

end Real

namespace HasGeometricRateOfConvergence

variable {r : ℕ → ℝ} {q c : ℝ}

/-- A fixed-witness geometric rate bounds the sequence at each natural index. -/
theorem bound (h : HasGeometricRateOfConvergence r q c) (k : ℕ) :
    r k ≤ c * (1 - q) ^ k :=
  h k

/-- A one-step contraction estimate with factor `1 - q` and initial bound `c` yields the
corresponding geometric-rate owner statement. -/
theorem of_step_bound
    (hq₁ : q ≤ 1)
    (h0 : r 0 ≤ c)
    (hstep : ∀ k : ℕ, r (k + 1) ≤ (1 - q) * r k) :
    HasGeometricRateOfConvergence r q c := by
  intro k
  induction k with
  | zero =>
      simpa using h0
  | succ k ih =>
      calc
        r (k + 1) ≤ (1 - q) * r k := hstep k
        _ ≤ (1 - q) * (c * (1 - q) ^ k) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq₁)
        _ = c * (1 - q) ^ (k + 1) := by
          rw [pow_succ]
          ring

/-- If each term of a real sequence is at most the preceding term divided by `b > 1`,
then the sequence has geometric factor `b⁻¹` and initial coefficient `r 0`. -/
theorem of_div_step
    {b : ℝ} (hb : 1 < b) (hstep : ∀ k : ℕ, r (k + 1) ≤ r k / b) :
    HasGeometricRateOfConvergence r (1 - b⁻¹) (r 0) := by
  have hinv : 0 ≤ b⁻¹ := inv_nonneg.mpr (lt_trans zero_lt_one hb).le
  refine of_step_bound (sub_le_self 1 hinv) le_rfl ?_
  intro k
  simpa only [sub_sub_cancel, div_eq_mul_inv, mul_comm] using hstep k

/-- A nonnegative geometric-rate bound gives the canonical asymptotic estimate
`r =O[atTop] (fun k ↦ (1 - q)^k)`. -/
theorem isBigO
    (h : HasGeometricRateOfConvergence r q c)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hc : 0 ≤ c) :
    r =O[atTop] (fun k : ℕ ↦ (1 - q) ^ k) := by
  refine IsBigO.of_bound c <| Filter.Eventually.of_forall fun k ↦ ?_
  calc
    ‖r k‖ = r k := by simp [Real.norm_eq_abs, abs_of_nonneg (hr_nonneg k)]
    _ ≤ c * (1 - q) ^ k := h k
    _ ≤ c * ‖(1 - q) ^ k‖ := by
      exact mul_le_mul_of_nonneg_left (le_abs_self ((1 - q) ^ k)) hc

/-- A geometric decay estimate with nonnegative constant `c` and `0 < q ≤ 1` is bounded above by
the corresponding exponential estimate `c * exp (-q k)`. -/
-- Proof sketch: combine the pointwise geometric bound with the standard inequality
-- `(1 - q)^k ≤ exp (-q k)` valid for `0 < q ≤ 1`, then multiply by the nonnegative constant `c`.
theorem exp_bound
    (h : HasGeometricRateOfConvergence r q c)
    (hc : 0 ≤ c)
    (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (k : ℕ) :
    r k ≤ c * Real.exp (-(q * (k : ℝ))) := by
  -- First apply the pointwise bound, then bound the geometric factor by the exponential.
  calc
    r k ≤ c * (1 - q) ^ k := h k
    _ ≤ c * Real.exp (-(q * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.one_sub_pow_le_exp_neg_mul hq₁ k) hc

/-- A nonnegative sequence with a geometric rate and factor `0 < q < 1` converges to `0`. -/
-- Proof sketch: combine the geometric upper bound with the convergence
-- `(1 - q)^k → 0`, then squeeze `r k` between `0` and `c * (1 - q)^k`.
theorem tendsto_zero
    (h : HasGeometricRateOfConvergence r q c)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k) (hc : 0 ≤ c)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    Tendsto r atTop (nhds 0) := by
  have hcontract_nonneg : 0 ≤ 1 - q := by
    linarith
  have hpow : Tendsto (fun k : ℕ ↦ (1 - q) ^ k) atTop (nhds 0) := by
    -- The contraction factor lies in `[0, 1)`, so its powers tend to `0`.
    apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · exact hcontract_nonneg
    · linarith
  have hmajorant : Tendsto (fun k : ℕ ↦ c * (1 - q) ^ k) atTop (nhds 0) := by
    -- Multiplying by the fixed constant `c` preserves convergence to `0`.
    simpa using (tendsto_const_nhds (x := c)).mul hpow
  -- Squeeze the sequence between `0` and the vanishing majorant.
  exact squeeze_zero hr_nonneg (fun k ↦ h k) hmajorant

/-- The geometric estimate `r k ≤ c * (1 - q)^k` yields the logarithmic complexity threshold
`log (c / ε) / q`. -/
-- Proof sketch: first replace the geometric factor by the exponential bound
-- `c * exp (-q k)`, then solve `c * exp (-q k) ≤ ε` by taking logarithms and using
-- the lower bound on `k`.
theorem complexity_bound
    {ε : ℝ} (h : HasGeometricRateOfConvergence r q c)
    (hc : 0 < c) (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hε : 0 < ε)
    {k : ℕ} (hkComplexity : Real.log (c / ε) / q ≤ (k : ℝ)) :
    r k ≤ ε := by
  -- Chain the exponential bridge with the logarithmic threshold estimate.
  calc
    r k ≤ c * Real.exp (-(q * (k : ℝ))) := exp_bound h hc.le hq₀ hq₁ k
    _ ≤ ε := Real.mul_exp_neg_mul_le_of_log_div_le hc hε hq₀ hkComplexity

/-- The logarithm of `c / ε` in base `(1 - q)⁻¹`. For a sequence bounded above by
`c * (1 - q)^k`, this threshold guarantees an upper bound of `ε` when the base exceeds one
and `ε` is positive. -/
noncomputable abbrev iterationThreshold (q c ε : ℝ) : ℝ :=
  Real.logb ((1 - q)⁻¹) (c / ε)

/-- The exact geometric estimate `r k ≤ c * (1 - q)^k` yields the logarithmic threshold with base
`(1 - q)⁻¹`. -/
-- Proof sketch: rewrite the geometric factor as `((1 - q)⁻¹)⁻k`, then solve
-- `c * ((1 - q)⁻¹)⁻k ≤ ε` directly by taking logarithms in the base `(1 - q)⁻¹`.
theorem le_target_of_iterationThreshold_le
    {ε : ℝ} (h : HasGeometricRateOfConvergence r q c)
    (hq_contract : 1 < (1 - q)⁻¹) (hε : 0 < ε)
    {k : ℕ} (hk : iterationThreshold q c ε ≤ (k : ℝ)) :
    r k ≤ ε := by
  have hgeom : r k ≤ c * ((1 - q)⁻¹)⁻¹ ^ k := by
    simpa using h k
  have hbase_pos : 0 < (1 - q)⁻¹ := lt_trans zero_lt_one hq_contract
  have hterm : c * ((1 - q)⁻¹)⁻¹ ^ k ≤ ε := by
    by_cases hratio : 0 < c / ε
    · have hpow : c / ε ≤ ((1 - q)⁻¹) ^ (k : ℝ) := by
        exact (Real.logb_le_iff_le_rpow hq_contract hratio).1 <| by
          simpa [iterationThreshold] using hk
      have hmul : c ≤ ((1 - q)⁻¹) ^ (k : ℝ) * ε := (div_le_iff₀ hε).1 hpow
      have hpow_pos : 0 < ((1 - q)⁻¹) ^ (k : ℝ) := Real.rpow_pos_of_pos hbase_pos _
      have : c * (((1 - q)⁻¹) ^ (k : ℝ))⁻¹ ≤ ε := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpow_pos]
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      simpa [Real.rpow_natCast, inv_pow] using this
    · have hc_nonpos : c ≤ 0 := by
        by_contra hc_nonpos
        have hc_pos : 0 < c := lt_of_not_ge hc_nonpos
        have : 0 < c / ε := by positivity
        exact hratio this
      have hpow_nonneg : 0 ≤ ((1 - q)⁻¹)⁻¹ ^ k := by
        exact pow_nonneg (inv_nonneg.mpr hbase_pos.le) _
      exact (mul_nonpos_of_nonpos_of_nonneg hc_nonpos hpow_nonneg).trans hε.le
  exact hgeom.trans hterm

/-- The natural ceiling of the exact logarithmic iteration threshold gives a valid iterate index at
which the target error level is reached. -/
theorem le_target_at_natCeil_iterationThreshold
    {ε : ℝ} (h : HasGeometricRateOfConvergence r q c)
    (hq_contract : 1 < (1 - q)⁻¹) (hε : 0 < ε) :
    r ⌈iterationThreshold q c ε⌉₊ ≤ ε := by
  simpa using le_target_of_iterationThreshold_le h hq_contract hε (Nat.le_ceil _)

/-- For a real sequence satisfying `r (k + 1) ≤ r k / b` with `b > 1`, a positive target
`δ` bounds the sequence at each natural index at least `log_b (r 0 / δ)`. -/
theorem le_target_of_div_step_of_logThreshold_le
    {b δ : ℝ} (hb : 1 < b) (hδ : 0 < δ)
    (hstep : ∀ k : ℕ, r (k + 1) ≤ r k / b)
    {k : ℕ} (hk : Real.logb b (r 0 / δ) ≤ (k : ℝ)) :
    r k ≤ δ := by
  -- For the contraction factor b⁻¹, the reciprocal base in the threshold is b.
  have hbase : (1 - (1 - b⁻¹))⁻¹ = b := by
    rw [sub_sub_cancel, inv_inv]
  refine le_target_of_iterationThreshold_le (of_div_step hb hstep) ?_ hδ ?_
  · simpa only [hbase] using hb
  · simpa only [iterationThreshold, hbase] using hk

/-- For a real sequence satisfying `r (k + 1) ≤ r k / b` with `b > 1`, the term at the natural
ceiling of `log_b (r 0 / δ)` is at most the positive target `δ`. -/
theorem le_target_at_natCeil_logThreshold_of_div_step
    {b δ : ℝ} (hb : 1 < b) (hδ : 0 < δ)
    (hstep : ∀ k : ℕ, r (k + 1) ≤ r k / b) :
    r ⌈Real.logb b (r 0 / δ)⌉₊ ≤ δ :=
  le_target_of_div_step_of_logThreshold_le hb hδ hstep (Nat.le_ceil _)

end HasGeometricRateOfConvergence
