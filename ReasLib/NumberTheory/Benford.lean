/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Nat.LeadingDigit
public import ReasLib.NumberTheory.IrrationalLogarithm
public import ReasLib.Dynamics.Ergodic.AddCircleEquidistribution
import Mathlib.Tactic.Ring

/-!
# Benford's law for powers

For a squarefree base `p` and an integer `q` with `2 ≤ q < p`, the proportion
of the first `n` positive powers of `q` with leading base-`p` digit `d`
tends to `(log (d + 1) - log d) / log p` for `1 ≤ d < p`.

The leading-digit condition is equivalent to the fractional part of
`i * logb p q` lying in the half-open interval from `logb p d` to
`logb p (d + 1)`. The logarithm ratio is irrational under the stated
hypotheses, so equidistribution gives the interval length as the limit.
-/

public section

open Filter
open scoped Topology

namespace Nat

/-- On every finite prefix, the leading-digit condition for `q ^ i`
is exactly the logarithmic interval condition for `i * logb p q`. -/
private theorem leadingDigit_filter_eq_fract_logb_filter {p q d n : ℕ}
    (hp : 1 < p) (hq : q ≠ 0) (hd1 : 1 ≤ d) (hd_lt : d < p) :
    (Finset.Icc 1 n).filter (fun i : ℕ ↦ leadingDigit p (q ^ i) = d) =
      (Finset.Icc 1 n).filter (fun i : ℕ ↦
        Int.fract ((i : ℝ) * Real.logb p q) ∈ Set.Ico (Real.logb p d) (Real.logb p (d + 1))) := by
  -- Proof comment: this is the finite-prefix version of the digit/logarithm bridge specialized
  -- to powers of `q`.
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  intro _hi
  have hpow_ne : q ^ i ≠ 0 := pow_ne_zero _ hq
  have hlogb_pow : Real.logb (p : ℝ) ((q ^ i : ℕ) : ℝ) = (i : ℝ) * Real.logb p q := by
    rw [Nat.cast_pow, Real.logb_pow]
  rw [leadingDigit_eq_iff_fract_logb_mem_Ico hp hpow_ne hd1 hd_lt, hlogb_pow]

-- Proof sketch: write the leading base-`p` digit of `q^i` as the indicator of the interval
-- `[log d / log p, log (d + 1) / log p)` for the fractional parts of `i * log q / log p`, then
-- apply equidistribution on the circle using the squarefreeness hypothesis on `p`.
/-- For squarefree `p`, `2 ≤ q < p`, and `1 ≤ d < p`, the fraction of powers
`q^i` with `1 ≤ i ≤ n` whose leading base-`p` digit is `d` converges to the Benford
frequency `(Real.log (d + 1) - Real.log d) / Real.log p`. -/
theorem tendsto_leadingDigit_frequency_pow
    {p q d : ℕ} (hpSq : Squarefree p) (hq2 : 2 ≤ q) (hq_lt : q < p)
    (hd1 : 1 ≤ d) (hd_lt : d < p) :
    Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 1 n).filter (fun i : ℕ ↦
            leadingDigit p (q ^ i) = d)).card : ℝ) / n)
      atTop
      (𝓝 ((Real.log (d + 1) - Real.log d) / Real.log p)) := by
  let α : ℝ := Real.logb p q
  have hp : 1 < p := lt_trans hq2 hq_lt
  have hp_real : (1 : ℝ) < p := by
    exact_mod_cast hp
  have hα : Irrational α := irrational_logb_of_squarefree hpSq hq2 hq_lt
  have ha_nonneg : 0 ≤ Real.logb p d := by
    exact Real.logb_nonneg hp_real (by exact_mod_cast hd1)
  have hb_le_one : Real.logb p (d + 1) ≤ 1 := by
    have hdp : (d + 1 : ℕ) ≤ p := Nat.succ_le_of_lt hd_lt
    have hcast : ((d + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdp
    have hle :=
      (Real.logb_le_logb (b := (p : ℝ)) hp_real
        (by exact_mod_cast Nat.succ_pos d) (by exact_mod_cast (lt_trans Nat.zero_lt_one hp))).2 hcast
    simpa [Real.logb_self_eq_one hp_real] using hle
  have hab : Real.logb p d < Real.logb p (d + 1) := by
    exact
      Real.logb_lt_logb (b := (p : ℝ)) hp_real
        (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1))
        (by exact_mod_cast Nat.lt_succ_self d)
  have hnot_full :
      Real.logb p d ≠ 0 ∨ Real.logb p (d + 1) ≠ 1 := by
    by_contra h
    push Not at h
    have hd_eq_one : d = 1 := by
      have hd0 : 0 < (d : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1)
      have hd_eq_one_real : (d : ℝ) = 1 :=
        Real.eq_one_of_pos_of_logb_eq_zero (b := (p : ℝ)) hp_real hd0 h.1
      exact_mod_cast hd_eq_one_real
    have hdp_eq : d + 1 = p := by
      have hlog_eq : Real.logb (p : ℝ) ((d + 1 : ℕ) : ℝ) = Real.logb (p : ℝ) (p : ℝ) := by
        simpa [Real.logb_self_eq_one hp_real] using h.2
      have hd1_pos : 0 < (d + 1 : ℝ) := by positivity
      have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hp)
      have hdp_eq_real : ((d + 1 : ℕ) : ℝ) = (p : ℝ) :=
        (Real.strictMonoOn_logb (b := (p : ℝ)) hp_real).injOn
          (by simpa using hd1_pos) (by simpa using hp_pos) hlog_eq
      exact_mod_cast hdp_eq_real
    have hp_eq_two : p = 2 := by omega
    exact (Nat.not_lt_of_ge hq2) (by simpa [hp_eq_two] using hq_lt)
  have horbit :
      Tendsto
        (fun n : ℕ ↦
          (((Finset.Icc 1 n).filter (fun i : ℕ ↦
              Int.fract ((i : ℝ) * α) ∈
                Set.Ico (Real.logb p d) (Real.logb p (d + 1)))).card : ℝ) / n)
        atTop
        (𝓝 (Real.logb p (d + 1) - Real.logb p d)) :=
    UnitAddCircle.tendsto_fract_mul_Ico_frequency hα ha_nonneg hab hb_le_one hnot_full
  have hEventually :
      (fun n : ℕ ↦
        (((Finset.Icc 1 n).filter (fun i : ℕ ↦
            leadingDigit p (q ^ i) = d)).card : ℝ) / n)
      =ᶠ[atTop]
        fun n : ℕ ↦
          (((Finset.Icc 1 n).filter (fun i : ℕ ↦
              Int.fract ((i : ℝ) * α) ∈
                Set.Ico (Real.logb p d) (Real.logb p (d + 1)))).card : ℝ) / n := by
    refine Filter.Eventually.of_forall ?_
    intro n
    simpa [α] using congrArg (fun t : Finset ℕ => (t.card : ℝ) / n)
      (leadingDigit_filter_eq_fract_logb_filter (n := n) hp (by omega) hd1 hd_lt)
  have hlimit :
      Real.logb p (d + 1) - Real.logb p d =
        (Real.log (d + 1) - Real.log d) / Real.log p := by
    rw [Real.logb, Real.logb, div_eq_mul_inv, div_eq_mul_inv]
    ring
  simpa [hlimit] using (tendsto_congr' hEventually).2 horbit

end Nat
