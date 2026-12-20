/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometrically weighted exponential series

For `0 < c < 1`, the pointwise series with terms `exp (X (n + 1) ω) * c^(n + 1)`
takes values in the extended nonnegative reals. An eventual bound of
`(-log c) * n / 2` on the exponent gives a geometric majorant and a finite sum.
If the exponents exceed `(-log c) * n` infinitely often, the corresponding terms
are bounded below by `c` along those indices and the sum is infinite.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 5.
-/

@[expose] public section

open Filter
open scoped BigOperators ENNReal Topology

universe u

variable {Ω : Type u}

noncomputable section

namespace Real

/-- The ENNReal-valued weighted exponential series of a real family, with positive indexing
`X 1, X 2, ...` and geometric weight `c ∈ (0, 1)`. -/
def weightedExpSeries (X : ℕ → Ω → ℝ) (c : Set.Ioo (0 : ℝ) 1) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (Real.exp (X (n + 1) ω) * (c : ℝ) ^ (n + 1))

/-- For `0 < c < 1`, the power `c^(n+1)` equals the exponential with exponent
`(n + 1) * log c`. -/
private lemma pow_eq_exp_nat_mul_log (c : Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (c : ℝ) ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log (c : ℝ)) := by
  -- Proof comment: rewrite the positive base as `exp (log c)` and collapse the repeated product
  -- with the standard `exp_nat_mul` identity.
  have hc : (c : ℝ) = Real.exp (Real.log (c : ℝ)) := by
    simpa using (Real.exp_log c.2.1).symm
  rw [hc]
  simpa using (Real.exp_nat_mul (Real.log (c : ℝ)) (n + 1)).symm

/-- For `0 < c < 1`, multiplication by `c^(n+1)` cancels the exponential
with exponent `(-log c) * n`, leaving `c`. -/
private lemma exp_neg_log_mul_nat_mul_pow_succ (c : Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    Real.exp ((-Real.log (c : ℝ)) * n) * (c : ℝ) ^ (n + 1) = (c : ℝ) := by
  -- Proof comment: after converting the power to an exponential, the two exponents combine to
  -- exactly `log c`.
  calc
    Real.exp ((-Real.log (c : ℝ)) * n) * (c : ℝ) ^ (n + 1)
        = Real.exp ((-Real.log (c : ℝ)) * n) *
            Real.exp (((n + 1 : ℕ) : ℝ) * Real.log (c : ℝ)) := by
            rw [pow_eq_exp_nat_mul_log]
    _ = Real.exp ((-Real.log (c : ℝ)) * n + (((n + 1 : ℕ) : ℝ) * Real.log (c : ℝ))) := by
          rw [← Real.exp_add]
    _ = Real.exp (Real.log (c : ℝ)) := by
          congr 1
          norm_num [Nat.cast_add, Nat.cast_one]
          ring
    _ = (c : ℝ) := by
          simpa using (Real.exp_log c.2.1)

/-- For `0 < c < 1`, the bound `x ≤ ((-log c) / 2) * n` gives the geometric
majorant `exp x * c^(n+1) ≤ c * exp(log c / 2)^n`. -/
private lemma exp_mul_pow_succ_le_geometric
    (c : Set.Ioo (0 : ℝ) 1) (n : ℕ) {x : ℝ}
    (hx : x ≤ ((-Real.log (c : ℝ)) / 2) * n) :
    Real.exp x * (c : ℝ) ^ (n + 1) ≤
      (c : ℝ) * (Real.exp (Real.log (c : ℝ) / 2)) ^ n := by
  -- Proof comment: convert the power to an exponential, combine the exponents once, and use the
  -- linear bound to compare against the geometric rate `exp (log c / 2)`.
  have hExponent :
      x + (((n + 1 : ℕ) : ℝ) * Real.log (c : ℝ)) ≤
        Real.log (c : ℝ) + ((n : ℕ) : ℝ) * (Real.log (c : ℝ) / 2) := by
    norm_num [Nat.cast_add, Nat.cast_one] at hx ⊢
    linarith
  calc
    Real.exp x * (c : ℝ) ^ (n + 1)
        = Real.exp x * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log (c : ℝ)) := by
            rw [pow_eq_exp_nat_mul_log]
    _ = Real.exp (x + (((n + 1 : ℕ) : ℝ) * Real.log (c : ℝ))) := by
          rw [← Real.exp_add]
    _ ≤ Real.exp (Real.log (c : ℝ) + ((n : ℕ) : ℝ) * (Real.log (c : ℝ) / 2)) := by
          exact Real.exp_le_exp.mpr hExponent
    _ = Real.exp (Real.log (c : ℝ)) *
          Real.exp (((n : ℕ) : ℝ) * (Real.log (c : ℝ) / 2)) := by
            rw [Real.exp_add]
    _ = (c : ℝ) * (Real.exp (Real.log (c : ℝ) / 2)) ^ n := by
          rw [Real.exp_log c.2.1, Real.exp_nat_mul]

/-- For `0 < c < 1`, an eventual bound `X (n + 1) ω ≤ ((-log c) / 2) * n`
makes the weighted exponential series finite by comparison with a geometric series. -/
lemma weightedExpSeries_lt_top_of_eventually_le
    (X : ℕ → Ω → ℝ) (c : Set.Ioo (0 : ℝ) 1) {ω : Ω}
    (hω : ∀ᶠ n in atTop, X (n + 1) ω ≤ ((-Real.log (c : ℝ)) / 2) * n) :
    weightedExpSeries X c ω < ∞ := by
  -- Isolate the exp/log/pow normalization in a one-term geometric majorant
  -- before applying the comparison test to the tail.
  let r : ℝ := Real.exp (Real.log (c : ℝ) / 2)
  let term : ℕ → ℝ := fun n ↦ Real.exp (X (n + 1) ω) * (c : ℝ) ^ (n + 1)
  have hr_nonneg : 0 ≤ r := by
    -- Proof comment: the geometric ratio is an exponential, so it is nonnegative.
    dsimp [r]
    positivity
  have hr_lt_one : r < 1 := by
    -- Proof comment: `log c < 0` for `0 < c < 1`, hence `exp (log c / 2)` lies strictly below `1`.
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    linarith [Real.log_neg c.2.1 c.2.2]
  rcases Filter.eventually_atTop.mp hω with ⟨N, hN⟩
  have hterm_nonneg : ∀ n, 0 ≤ term n := by
    -- Proof comment: every weighted exponential term is a product of nonnegative real numbers.
    intro n
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg c.2.1.le _)
  have hgeom : Summable (fun n : ℕ ↦ (c : ℝ) * r ^ n) := by
    -- Proof comment: once the ratio is in `[0, 1)`, the standard geometric series is summable.
    simpa [r] using (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (c : ℝ)
  have htail_summable : Summable (fun k : ℕ ↦ term (k + N)) := by
    -- Proof comment: compare each tail term with the same-index geometric term.
    refine Summable.of_nonneg_of_le (fun k ↦ hterm_nonneg (k + N)) ?_ hgeom
    intro k
    have hmajorant :
        term (k + N) ≤ (c : ℝ) * r ^ (k + N) := by
      exact
        exp_mul_pow_succ_le_geometric c (k + N)
          (x := X (k + N + 1) ω)
          (hN (k + N) (Nat.le_add_left N k))
    have hpowN : r ^ N ≤ 1 := by
      exact pow_le_one₀ hr_nonneg hr_lt_one.le
    have hk_nonneg : 0 ≤ (c : ℝ) * r ^ k := by
      exact mul_nonneg c.2.1.le (pow_nonneg hr_nonneg _)
    calc
      term (k + N) ≤ (c : ℝ) * r ^ (k + N) := hmajorant
      _ = ((c : ℝ) * r ^ k) * r ^ N := by
            rw [pow_add]
            ring
      _ ≤ ((c : ℝ) * r ^ k) * 1 := by
            exact mul_le_mul_of_nonneg_left hpowN hk_nonneg
      _ = (c : ℝ) * r ^ k := by ring
  have hterm_summable : Summable term := by
    -- Proof comment: summability of one tail is equivalent to summability of the whole series.
    exact (summable_nat_add_iff (f := term) N).mp htail_summable
  -- Proof comment: the ENNReal series is the image of a summable nonnegative real series.
  rw [weightedExpSeries, ← ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hterm_summable]
  exact ENNReal.ofReal_lt_top

/-- For `0 < c < 1`, exceeding the threshold `(-log c) * n` gives the fixed
positive lower bound `ofReal c` on the weighted exponential term with weight `c^(n+1)`. -/
private lemma ofReal_le_exp_mul_pow_succ_of_lt
    (Y : ℕ → Ω → ℝ) (c : Set.Ioo (0 : ℝ) 1) {ω : Ω} (n : ℕ)
    (hn : (-Real.log (c : ℝ)) * n < Y n ω) :
    ENNReal.ofReal (c : ℝ) ≤
      ENNReal.ofReal (Real.exp (Y n ω) * (c : ℝ) ^ (n + 1)) := by
  -- Proof comment: monotonicity of `exp` upgrades the threshold hit to a lower bound on the
  -- exponential factor, and `exp_neg_log_mul_nat_mul_pow_succ` turns the threshold term into `c`.
  have hExp :
      Real.exp ((-Real.log (c : ℝ)) * n) ≤ Real.exp (Y n ω) := by
    exact le_of_lt (Real.exp_lt_exp.mpr hn)
  have hPow_nonneg : 0 ≤ (c : ℝ) ^ (n + 1) := by
    exact pow_nonneg c.2.1.le _
  have hMul :
      Real.exp ((-Real.log (c : ℝ)) * n) * (c : ℝ) ^ (n + 1) ≤
        Real.exp (Y n ω) * (c : ℝ) ^ (n + 1) := by
    exact mul_le_mul_of_nonneg_right hExp hPow_nonneg
  have hThreshold :
      Real.exp ((-Real.log (c : ℝ)) * n) * (c : ℝ) ^ (n + 1) = (c : ℝ) := by
    -- Proof comment: rewrite the threshold term once in the spelling used by the monotonicity step.
    exact exp_neg_log_mul_nat_mul_pow_succ c n
  have hReal : (c : ℝ) ≤ Real.exp (Y n ω) * (c : ℝ) ^ (n + 1) := by
    calc
      (c : ℝ) = Real.exp ((-Real.log (c : ℝ)) * n) * (c : ℝ) ^ (n + 1) := by
        simpa using hThreshold.symm
      _ ≤ Real.exp (Y n ω) * (c : ℝ) ^ (n + 1) := hMul
  exact ENNReal.ofReal_le_ofReal hReal

/-- For `0 < c < 1`, infinitely many exceedances of `(-log c) * n` by `Y n ω`
force the ENNReal sum of `exp (Y n ω) * c^(n+1)` to equal infinity. -/
lemma tsum_exp_mul_pow_succ_eq_top_of_frequently_lt
    (Y : ℕ → Ω → ℝ) (c : Set.Ioo (0 : ℝ) 1) {ω : Ω}
    (hω : ∃ᶠ n in atTop, (-Real.log (c : ℝ)) * n < Y n ω) :
    (∑' n, ENNReal.ofReal (Real.exp (Y n ω) * (c : ℝ) ^ (n + 1))) = ∞ := by
  -- Stay in ENNReal and contradict `term n → 0` with the fixed lower bound
  -- contributed by infinitely many threshold hits.
  let term : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (Y n ω) * (c : ℝ) ^ (n + 1))
  by_contra hfinite
  have htend : Tendsto term atTop (nhds 0) := by
    -- Proof comment: a finite ENNReal sum forces its nonnegative summands to tend to zero.
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top (by simpa [term] using hfinite)
  have hhalf_pos : 0 < ENNReal.ofReal ((c : ℝ) / 2) := by
    -- Proof comment: the contradiction threshold must stay strictly positive.
    refine ENNReal.ofReal_pos.2 ?_
    nlinarith [c.2.1]
  have hsmall : ∀ᶠ n in atTop, term n ≤ ENNReal.ofReal ((c : ℝ) / 2) := by
    -- Proof comment: eventual smallness comes directly from `term n → 0`.
    rcases (ENNReal.tendsto_atTop_zero.mp htend) (ENNReal.ofReal ((c : ℝ) / 2)) hhalf_pos with
      ⟨N, hN⟩
    exact Filter.eventually_atTop.mpr ⟨N, hN⟩
  have hhalf_lt_c : ENNReal.ofReal ((c : ℝ) / 2) < ENNReal.ofReal (c : ℝ) := by
    -- Proof comment: the frequent lower bound is strictly above the eventual threshold `c / 2`.
    refine (ENNReal.ofReal_lt_ofReal_iff c.2.1).2 ?_
    nlinarith [c.2.1]
  have hlarge : ∃ᶠ n in atTop, ENNReal.ofReal ((c : ℝ) / 2) < term n := by
    -- Proof comment: every threshold hit yields a term at least `c`, hence certainly above `c/2`.
    refine hω.mono ?_
    intro n hn
    have hconst : ENNReal.ofReal (c : ℝ) ≤ term n := by
      simpa [term] using ofReal_le_exp_mul_pow_succ_of_lt Y c n hn
    exact lt_of_lt_of_le hhalf_lt_c hconst
  have hnot_large : ¬ ∃ᶠ n in atTop, ENNReal.ofReal ((c : ℝ) / 2) < term n := by
    -- Proof comment: eventual upper bounds exclude frequent visits above the same threshold.
    rw [Filter.not_frequently]
    exact hsmall.mono fun n hn => not_lt.mpr hn
  exact hnot_large hlarge

end Real
