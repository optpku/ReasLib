/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stirling's formula along an external scale

If a sequence of natural numbers `m n` satisfies `m n / n → p > 0`,
then `(log ((m n)!) - (m n * log n - m n)) / n` tends to
`p * log p`. The logarithm of the Stirling sequence stays bounded, and its
contribution and the logarithmic correction vanish after division by `n`.
This form is used to extract entropy terms from factorials.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open Filter
open scoped Topology

namespace Stirling

/-- An eventually bounded real sequence divided by `n` tends to `0`. -/
private theorem eventuallyBounded_div_nat_tendsto_zero {u : ℕ → ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (hu : ∀ᶠ n : ℕ in atTop, |u n| ≤ C) :
    Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 0) := by
  -- Proof comment: control the norm of `u n / n` by the deterministic bound `C / n`, whose limit
  -- is the standard `0`.
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  · filter_upwards [hu] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)]
    exact div_le_div_of_nonneg_right hn (show 0 ≤ (n : ℝ) by positivity)

/-- A convergent real sequence divided by `n` tends to `0`. -/
private theorem tendsto_div_nat_tendsto_zero_of_tendsto {u : ℕ → ℝ} {l : ℝ}
    (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 0) := by
  have hBound :
      ∀ᶠ n : ℕ in atTop, |u n| ≤ |l| + 1 := by
    -- Proof comment: every convergent real sequence is eventually trapped in a unit ball around
    -- its limit, hence eventually bounded.
    filter_upwards [hu (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
    have hdist : |u n - l| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hn
    calc
      |u n| = |(u n - l) + l| := by ring_nf
      _ ≤ |u n - l| + |l| := abs_add_le _ _
      _ ≤ |l| + 1 := by linarith
  exact eventuallyBounded_div_nat_tendsto_zero (show 0 ≤ |l| + 1 by positivity) hBound

/-- If `m n / n` tends to a positive real `p`, then subtracting `m n * log n - m n`
from the logarithm of `(m n)!` and dividing by `n` gives a sequence tending to `p * log p`. -/
theorem tendsto_log_factorial_sub_scale_div
    (m : ℕ → ℕ) {p : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / n)) atTop (𝓝 p))
    (hp : 0 < p) :
    Tendsto
      (fun n : ℕ ↦ (Real.log (Nat.factorial (m n)) - ((m n : ℝ) * Real.log n - (m n : ℝ))) / n)
      atTop
      (𝓝 (p * Real.log p)) := by
  have hmPos :
      ∀ᶠ n : ℕ in atTop, 0 < m n := by
    -- Proof comment: a positive limiting proportion forces the integer sequence `m n` to be
    -- eventually positive as well.
    filter_upwards [hm (Ioi_mem_nhds (by linarith : p / 2 < p)), Filter.eventually_ge_atTop 1]
      with n hn hn1
    have hratio : p / 2 < (m n : ℝ) / n := by
      simpa using hn
    have hnReal : 0 < (n : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mp hn1
    have hmReal : 0 < (m n : ℝ) := by
      have hratioPos : 0 < (m n : ℝ) / n := by
        have hpHalf : 0 < p / 2 := by positivity
        exact lt_trans hpHalf hratio
      exact (div_pos_iff_of_pos_right hnReal).1 hratioPos
    exact_mod_cast hmReal
  have hMain :
      Tendsto
        (fun n : ℕ ↦ ((m n : ℝ) / n) * Real.log ((m n : ℝ) / n))
        atTop
        (𝓝 (p * Real.log p)) := by
    -- Proof comment: the entropy contribution is the product of the convergent proportion and its
    -- logarithm.
    refine hm.mul ?_
    exact ((Real.continuousAt_log (by positivity : p ≠ 0)).tendsto).comp hm
  have hStirlingDiv :
      Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq (m n)) / n) atTop (𝓝 0) := by
    have hBound :
        ∀ᶠ n : ℕ in atTop,
          |Real.log (Stirling.stirlingSeq (m n))| ≤
            max |Real.log (Stirling.stirlingSeq 1)| |Real.log (Real.sqrt Real.pi)| := by
      -- Proof comment: the positive Stirling sequence stays between its first value and its
      -- limiting lower bound `√π`, so its logarithm is uniformly bounded.
      filter_upwards [hmPos] with n hn
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨k, hk⟩
      rw [hk]
      have hLower :
          Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq (k + 1)) := by
        exact Real.log_le_log (by positivity) (Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero k))
      have hUpperSeq : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 := by
        simpa using Stirling.stirlingSeq'_antitone (show 0 ≤ k by exact Nat.zero_le k)
      have hUpper :
          Real.log (Stirling.stirlingSeq (k + 1)) ≤ Real.log (Stirling.stirlingSeq 1) := by
        exact Real.log_le_log (Stirling.stirlingSeq'_pos k) hUpperSeq
      simpa [max_comm] using (abs_le_max_abs_abs hLower hUpper)
    exact
      eventuallyBounded_div_nat_tendsto_zero
        (show
          0 ≤ max |Real.log (Stirling.stirlingSeq 1)| |Real.log (Real.sqrt Real.pi)| by positivity)
        hBound
  have hLogNatDiv :
      Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) := by
    -- Proof comment: logarithmic growth is negligible compared with the linear scale `n`.
    simpa [Function.comp_def, pow_one] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have hScaledLogDiv :
      Tendsto (fun n : ℕ ↦ Real.log (2 * ((m n : ℝ) / n)) / n) atTop (𝓝 0) := by
    -- Proof comment: after removing the ambient scale `n`, the logarithm of the bounded ratio term
    -- contributes only a vanishing `1 / n` factor.
    refine tendsto_div_nat_tendsto_zero_of_tendsto (l := Real.log (2 * p)) ?_
    have hScaled :
        Tendsto (fun n : ℕ ↦ 2 * ((m n : ℝ) / n)) atTop (𝓝 (2 * p)) :=
      tendsto_const_nhds.mul hm
    exact ((Real.continuousAt_log (by positivity : 2 * p ≠ 0)).tendsto).comp hScaled
  have hHalfLogDiv :
      Tendsto
        (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log (2 * (m n : ℝ)) / n))
        atTop
        (𝓝 0) := by
    have hRewrite :
        (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log (2 * (m n : ℝ)) / n)) =ᶠ[atTop]
          fun n : ℕ ↦
            (1 / 2 : ℝ) * (Real.log n / n) +
              (1 / 2 : ℝ) * (Real.log (2 * ((m n : ℝ) / n)) / n) := by
      -- Proof comment: split `log (2 * m n)` into the ambient scale `log n` and the normalized
      -- ratio `log (2 * (m n / n))`.
      filter_upwards [hmPos, Filter.eventually_ge_atTop 1] with n hmPosN hn
      have hnReal : 0 < (n : ℝ) := by
        exact_mod_cast Nat.succ_le_iff.mp hn
      have hmReal : 0 < (m n : ℝ) := by
        exact_mod_cast hmPosN
      have hMul :
          (n : ℝ) * (2 * ((m n : ℝ) / n)) = 2 * (m n : ℝ) := by
        field_simp [hnReal.ne']
      rw [← hMul, Real.log_mul hnReal.ne' (by positivity), add_div, mul_add]
    have hLeft :
        Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log n / n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hLogNatDiv : Tendsto
        (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log n / n)) atTop (𝓝 ((1 / 2 : ℝ) * 0)))
    have hRight :
        Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log (2 * ((m n : ℝ) / n)) / n)) atTop (𝓝 0) :=
      by
        simpa using (tendsto_const_nhds.mul hScaledLogDiv : Tendsto
          (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log (2 * ((m n : ℝ) / n)) / n))
          atTop (𝓝 ((1 / 2 : ℝ) * 0)))
    have hSum :
        Tendsto
          (fun n : ℕ ↦
            (1 / 2 : ℝ) * (Real.log n / n) +
              (1 / 2 : ℝ) * (Real.log (2 * ((m n : ℝ) / n)) / n))
          atTop
          (𝓝 0) := by
      simpa using
        (hLeft.add hRight : Tendsto
          (fun n : ℕ ↦
            (1 / 2 : ℝ) * (Real.log n / n) +
              (1 / 2 : ℝ) * (Real.log (2 * ((m n : ℝ) / n)) / n))
          atTop
          (𝓝 (0 + 0)))
    exact hSum.congr' hRewrite.symm
  have hEventually :
      (fun n : ℕ ↦
        (Real.log (Nat.factorial (m n)) - ((m n : ℝ) * Real.log n - (m n : ℝ))) / n) =ᶠ[atTop]
        fun n : ℕ ↦
          Real.log (Stirling.stirlingSeq (m n)) / n +
            (1 / 2 : ℝ) * (Real.log (2 * (m n : ℝ)) / n) +
              ((m n : ℝ) / n) * Real.log ((m n : ℝ) / n) := by
    -- Proof comment: rewrite the logarithmic factorial through Stirling's identity, then isolate
    -- the three terms whose limits are already known.
    filter_upwards [hmPos, Filter.eventually_ge_atTop 1] with n hmPosN hn
    have hmReal : 0 < (m n : ℝ) := by
      exact_mod_cast hmPosN
    have hnReal : 0 < (n : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mp hn
    have hLogExp :
        Real.log ((m n : ℝ) / Real.exp 1) = Real.log (m n : ℝ) - 1 := by
      rw [Real.log_div hmReal.ne' (Real.exp_ne_zero _), Real.log_exp]
    have hLogSplit :
        Real.log (m n : ℝ) = Real.log ((m n : ℝ) / n) + Real.log n := by
      have hDiv :
          Real.log ((m n : ℝ) / n) = Real.log (m n : ℝ) - Real.log n := by
        rw [Real.log_div hmReal.ne' hnReal.ne']
      linarith
    have hFormula := Stirling.log_stirlingSeq_formula (m n)
    rw [hLogExp, hLogSplit] at hFormula
    have hMainEq :
        Real.log (Nat.factorial (m n)) - ((m n : ℝ) * Real.log n - (m n : ℝ)) =
          Real.log (Stirling.stirlingSeq (m n)) +
            1 / 2 * Real.log (2 * (m n : ℝ)) +
              (m n : ℝ) * Real.log ((m n : ℝ) / n) := by
      linarith
    have hn0 : (n : ℝ) ≠ 0 := hnReal.ne'
    rw [hMainEq, add_div, add_div]
    congr 1
    field_simp [hn0]
    ring
  -- Proof comment: after the exact decomposition, the bounded Stirling term and the logarithmic
  -- scale term vanish, leaving only the entropy contribution.
  simpa [add_assoc] using (hStirlingDiv.add hHalfLogDiv).add hMain |>.congr' hEventually.symm

end Stirling
