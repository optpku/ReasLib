/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.PoissonDifference
public import Mathlib.Analysis.Real.Sqrt
import ReasLib.Analysis.SpecialFunctions.CentralBinomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Asymptotics for equal Poisson counts

For independent Poisson counts of equal rate `μ / 2`, the probability of
agreement multiplied by `√μ` converges to `1 / √(2π)` as `μ` tends to infinity.
The proof conditions on the total count. An even total contributes a central
binomial probability, and the rescaled contribution concentrates on totals
near `μ`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open Filter MeasureTheory
open scoped NNReal

noncomputable section

namespace ProbabilityTheory

private abbrev poissonMass (r : ℝ≥0) (n : ℕ) : ℝ :=
  (poissonMeasure r).real {n}

private theorem hasSum_poissonMass (r : ℝ≥0) :
    HasSum (poissonMass r) 1 := by
  change HasSum (fun n : ℕ ↦ (poissonMeasure r).real {n}) 1
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

/-- Poisson masses satisfy the standard first-moment shift identity.
-/
private lemma poissonMass_succ_mul (μ : ℝ≥0) (n : ℕ) :
    poissonMass μ (n + 1) * (n + 1 : ℝ) = (μ : ℝ) * poissonMass μ n := by
  -- Proof comment: rewrite the `(n + 1)`-st Poisson mass by separating one power of `μ`
  -- and one factorial factor.
  simp only [poissonMass, poissonMeasure_real_singleton]
  rw [pow_succ, Nat.factorial_succ]
  have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hfac]
  norm_num [Nat.cast_add, Nat.cast_mul]
  ring

/-- The two-step Poisson shift gives the factorial second-moment
identity at the level of coefficients. -/
private lemma poissonMass_twoStep_mul (μ : ℝ≥0) (n : ℕ) :
    poissonMass μ (n + 2) * ((n + 2 : ℝ) * (n + 1 : ℝ)) =
      (μ : ℝ) ^ (2 : ℕ) * poissonMass μ n := by
  -- Proof comment: apply the one-step identity twice and regroup the scalar factors.
  have htmp := poissonMass_succ_mul μ (n + 1)
  have hsucc :
      poissonMass μ (n + 2) * (n + 2 : ℝ) = (μ : ℝ) * poissonMass μ (n + 1) := by
    norm_num [Nat.succ_eq_add_one, add_assoc] at htmp ⊢
    exact htmp
  calc
    poissonMass μ (n + 2) * ((n + 2 : ℝ) * (n + 1 : ℝ))
      = (poissonMass μ (n + 2) * (n + 2 : ℝ)) * (n + 1 : ℝ) := by ring
    _ = ((μ : ℝ) * poissonMass μ (n + 1)) * (n + 1 : ℝ) := by rw [hsucc]
    _ = (μ : ℝ) * (poissonMass μ (n + 1) * (n + 1 : ℝ)) := by ring
    _ = (μ : ℝ) * ((μ : ℝ) * poissonMass μ n) := by
          rw [poissonMass_succ_mul μ n]
    _ = (μ : ℝ) ^ (2 : ℕ) * poissonMass μ n := by ring

/-- The Poisson first-moment series is summable after shifting it to
the mass series with the one-step recursion. -/
private lemma summablePoissonFirstMoment (μ : ℝ≥0) :
    Summable (fun n : ℕ ↦ poissonMass μ n * (n : ℝ)) := by
  -- Proof comment: the shifted first-moment series agrees termwise with `(μ : ℝ)` times the
  -- summable Poisson mass series.
  have hshift :
      Summable (fun n : ℕ ↦ poissonMass μ (n + 1) * ((n + 1 : ℕ) : ℝ)) := by
    have hbase : Summable (fun n : ℕ ↦ (μ : ℝ) * poissonMass μ n) :=
      (hasSum_poissonMass μ).summable.mul_left (μ : ℝ)
    refine hbase.congr ?_
    intro n
    simpa using (poissonMass_succ_mul μ n).symm
  exact (summable_nat_add_iff 1).mp <| by
    simpa [Nat.succ_eq_add_one] using hshift

/-- The two-step Poisson recursion directly identifies the shifted
factorial second-moment series with `μ²` times the Poisson mass series. -/
private lemma hasSumPoissonShiftedFactorialSecondMoment (μ : ℝ≥0) :
    HasSum
      (fun n : ℕ ↦ poissonMass μ (n + 2) * ((n + 2 : ℝ) * (n + 1 : ℝ)))
      ((μ : ℝ) ^ (2 : ℕ)) := by
  -- Proof comment: the shifted series is exactly `μ²` times the mass series termwise.
  have hbase :
      HasSum (fun n : ℕ ↦ (μ : ℝ) ^ (2 : ℕ) * poissonMass μ n) ((μ : ℝ) ^ (2 : ℕ)) := by
    simpa using (hasSum_poissonMass μ).mul_left ((μ : ℝ) ^ (2 : ℕ))
  simpa [poissonMass_twoStep_mul, Nat.succ_eq_add_one, add_assoc] using hbase

/-- The factorial second-moment series is summable after shifting by
two indices and using the shifted factorial second-moment sum. -/
private lemma summablePoissonFactorialSecondMoment (μ : ℝ≥0) :
    Summable (fun n : ℕ ↦ poissonMass μ n * ((n : ℝ) * ((n : ℝ) - 1))) := by
  -- Proof comment: the shifted tail is summable because it already has a `HasSum`; shifting back
  -- by two indices recovers the original factorial-moment series.
  have hshifted :
      Summable (fun n : ℕ ↦ poissonMass μ (n + 2) * ((n + 2 : ℝ) * (n + 1 : ℝ))) :=
    (hasSumPoissonShiftedFactorialSecondMoment μ).summable
  have htail :
      Summable
        (fun n : ℕ ↦
          poissonMass μ (n + 2) * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))) := by
    refine hshifted.congr ?_
    intro n
    have hrewrite :
        (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) = (n + 2 : ℝ) * (n + 1 : ℝ) := by
      have hcast2 : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by
        norm_num [Nat.cast_add]
      rw [hcast2]
      ring
    rw [hrewrite]
  exact (_root_.summable_nat_add_iff
      (f := fun n : ℕ ↦ poissonMass μ n * ((n : ℝ) * ((n : ℝ) - 1))) 2).mp <| by
    simpa [Nat.succ_eq_add_one, add_assoc] using htail

/-- The Poisson first moment equals the rate parameter. -/
private lemma poissonFirstMoment_eq (μ : ℝ≥0) :
    ∑' n : ℕ, poissonMass μ n * (n : ℝ) = (μ : ℝ) := by
  -- Proof comment: peel off the zero term and rewrite the remaining tail by the one-step
  -- coefficient identity.
  have hs : Summable (fun n : ℕ ↦ poissonMass μ n * (n : ℝ)) :=
    summablePoissonFirstMoment μ
  rw [← hs.sum_add_tsum_nat_add 1]
  simp
  calc
    ∑' n : ℕ, poissonMass μ (n + 1) * ((n : ℝ) + 1)
      = ∑' n : ℕ, (μ : ℝ) * poissonMass μ n := by
          refine tsum_congr fun n ↦ ?_
          simpa using poissonMass_succ_mul μ n
    _ = (μ : ℝ) * ∑' n : ℕ, poissonMass μ n := by
          rw [tsum_mul_left]
    _ = (μ : ℝ) := by
          rw [(hasSum_poissonMass μ).tsum_eq]
          ring

/-- The Poisson factorial second moment equals `μ²`. -/
private lemma poissonFactorialSecondMoment_eq (μ : ℝ≥0) :
    ∑' n : ℕ, poissonMass μ n * ((n : ℝ) * ((n : ℝ) - 1)) = (μ : ℝ) ^ (2 : ℕ) := by
  -- Proof comment: the first two terms vanish, and the remaining tail is exactly the shifted
  -- `HasSum` from `hasSumPoissonShiftedFactorialSecondMoment`.
  have hs : Summable (fun n : ℕ ↦ poissonMass μ n * ((n : ℝ) * ((n : ℝ) - 1))) :=
    summablePoissonFactorialSecondMoment μ
  have htail :
      ∑' n : ℕ, poissonMass μ (n + 2) * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) =
        (μ : ℝ) ^ (2 : ℕ) := by
    calc
      ∑' n : ℕ, poissonMass μ (n + 2) * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))
        = ∑' n : ℕ, poissonMass μ (n + 2) * ((n + 2 : ℝ) * (n + 1 : ℝ)) := by
            refine tsum_congr fun n ↦ ?_
            have hrewrite :
                (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) = (n + 2 : ℝ) * (n + 1 : ℝ) := by
              have hcast2 : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by
                norm_num [Nat.cast_add]
              rw [hcast2]
              ring
            rw [hrewrite]
      _ = (μ : ℝ) ^ (2 : ℕ) := (hasSumPoissonShiftedFactorialSecondMoment μ).tsum_eq
  calc
    ∑' n : ℕ, poissonMass μ n * ((n : ℝ) * ((n : ℝ) - 1))
      = (∑ i ∈ Finset.range 2, poissonMass μ i * ((i : ℝ) * ((i : ℝ) - 1))) +
          ∑' n : ℕ, poissonMass μ (n + 2) * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) := by
            simpa using (hs.sum_add_tsum_nat_add 2).symm
    _ = ∑' n : ℕ, poissonMass μ (n + 2) * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) := by
          norm_num [Finset.sum_range_succ, Nat.cast_add]
    _ = (μ : ℝ) ^ (2 : ℕ) := htail

/-- The centered Poisson square series is summable. -/
private lemma summablePoissonCenteredSecondMoment (μ : ℝ≥0) :
    Summable (fun n : ℕ ↦ (((n : ℝ) - μ) ^ (2 : ℕ)) * poissonMass μ n) := by
  -- Proof comment: rewrite the centered square into factorial-second-moment, first-moment, and
  -- mass pieces, then sum those three already-controlled series.
  have hFactorial :
      Summable (fun n : ℕ ↦ poissonMass μ n * ((n : ℝ) * ((n : ℝ) - 1))) :=
    summablePoissonFactorialSecondMoment μ
  have hFirst :
      Summable (fun n : ℕ ↦ ((1 : ℝ) - 2 * (μ : ℝ)) * (poissonMass μ n * (n : ℝ))) :=
    (summablePoissonFirstMoment μ).mul_left ((1 : ℝ) - 2 * (μ : ℝ))
  have hMass :
      Summable (fun n : ℕ ↦ (μ : ℝ) ^ (2 : ℕ) * poissonMass μ n) :=
    (hasSum_poissonMass μ).summable.mul_left ((μ : ℝ) ^ (2 : ℕ))
  refine (hFactorial.add (hFirst.add hMass)).congr ?_
  intro n
  ring

/-- The centered second moment of a Poisson law equals its rate. -/
private lemma poissonCenteredSecondMoment_eq (μ : ℝ≥0) :
    ∑' n : ℕ, (((n : ℝ) - μ) ^ (2 : ℕ)) * poissonMass μ n = (μ : ℝ) := by
  -- Proof comment: after the additive decomposition of the centered square, each infinite sum is
  -- one of the three Poisson moment identities already proved.
  have hFactorial :
      Summable (fun n : ℕ ↦ poissonMass μ n * ((n : ℝ) * ((n : ℝ) - 1))) :=
    summablePoissonFactorialSecondMoment μ
  have hFirst :
      Summable (fun n : ℕ ↦ ((1 : ℝ) - 2 * (μ : ℝ)) * (poissonMass μ n * (n : ℝ))) :=
    (summablePoissonFirstMoment μ).mul_left ((1 : ℝ) - 2 * (μ : ℝ))
  have hMass :
      Summable (fun n : ℕ ↦ (μ : ℝ) ^ (2 : ℕ) * poissonMass μ n) :=
    (hasSum_poissonMass μ).summable.mul_left ((μ : ℝ) ^ (2 : ℕ))
  let a : ℕ → ℝ := fun n : ℕ ↦ poissonMass μ n * ((n : ℝ) * ((n : ℝ) - 1))
  let b : ℕ → ℝ := fun n : ℕ ↦ ((1 : ℝ) - 2 * (μ : ℝ)) * (poissonMass μ n * (n : ℝ))
  let c : ℕ → ℝ := fun n : ℕ ↦ (μ : ℝ) ^ (2 : ℕ) * poissonMass μ n
  calc
    ∑' n : ℕ, (((n : ℝ) - μ) ^ (2 : ℕ)) * poissonMass μ n
      = ∑' n : ℕ, (a n + (b n + c n)) := by
              refine tsum_congr fun n ↦ ?_
              dsimp [a, b, c]
              ring
    _ = (∑' n : ℕ, a n) + ∑' n : ℕ, (b n + c n) := by
              exact hFactorial.tsum_add (hFirst.add hMass)
    _ = (∑' n : ℕ, a n) + ((∑' n : ℕ, b n) + ∑' n : ℕ, c n) := by
              rw [hFirst.tsum_add hMass]
    _ = (μ : ℝ) := by
          dsimp [a, b, c]
          rw [poissonFactorialSecondMoment_eq, tsum_mul_left, poissonFirstMoment_eq, tsum_mul_left,
            (hasSum_poissonMass μ).tsum_eq]
          ring

/-- The Poisson relative-window tail is controlled by the centered
second moment via a direct Chebyshev-type comparison of series terms. -/
private lemma poissonRelativeWindowTail_le (δ : ℝ) (μ : ℝ≥0)
    (hδ : 0 < δ) (hμ : 0 < (μ : ℝ)) :
    ∑' n : ℕ, (if δ * (μ : ℝ) ≤ |(n : ℝ) - μ| then poissonMass μ n else 0) ≤
      1 / (δ ^ (2 : ℕ) * (μ : ℝ)) := by
  -- Proof comment: compare the indicator tail termwise with the centered-square series divided by
  -- `δ² μ²`, then evaluate that dominating series with the centered-moment identity.
  let tail : ℕ → ℝ := fun n : ℕ ↦
    if δ * (μ : ℝ) ≤ |(n : ℝ) - μ| then poissonMass μ n else 0
  let bound : ℕ → ℝ := fun n : ℕ ↦
    ((((n : ℝ) - μ) ^ (2 : ℕ)) * poissonMass μ n) / (δ ^ (2 : ℕ) * (μ : ℝ) ^ (2 : ℕ))
  have hden : 0 < δ ^ (2 : ℕ) * (μ : ℝ) ^ (2 : ℕ) := by
    positivity
  have hTailNonneg : ∀ n : ℕ, 0 ≤ tail n := by
    intro n
    by_cases h : δ * (μ : ℝ) ≤ |(n : ℝ) - μ|
    · simp [tail, h, measureReal_nonneg]
    · simp [tail, h]
  have hTailLeMass : ∀ n : ℕ, tail n ≤ poissonMass μ n := by
    intro n
    by_cases h : δ * (μ : ℝ) ≤ |(n : ℝ) - μ|
    · simp [tail, h]
    · simp [tail, h, measureReal_nonneg]
  have hTailSummable : Summable tail :=
    Summable.of_nonneg_of_le hTailNonneg hTailLeMass (hasSum_poissonMass μ).summable
  have hBoundSummable : Summable bound := by
    simpa [bound] using
      (summablePoissonCenteredSecondMoment μ).div_const (δ ^ (2 : ℕ) * (μ : ℝ) ^ (2 : ℕ))
  have hTailLeBound : ∀ n : ℕ, tail n ≤ bound n := by
    intro n
    by_cases h : δ * (μ : ℝ) ≤ |(n : ℝ) - μ|
    · have habs : |δ * (μ : ℝ)| ≤ |(n : ℝ) - μ| := by
        have hleft : |δ * (μ : ℝ)| = δ * (μ : ℝ) := by
          rw [abs_of_nonneg]
          positivity
        rw [hleft]
        exact h
      have hsq' : (δ * (μ : ℝ)) ^ (2 : ℕ) ≤ ((n : ℝ) - μ) ^ (2 : ℕ) := by
        exact (sq_le_sq).2 habs
      have hsq :
          δ ^ (2 : ℕ) * (μ : ℝ) ^ (2 : ℕ) ≤ ((n : ℝ) - μ) ^ (2 : ℕ) := by
        simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq'
      have hscale : 1 ≤ (((n : ℝ) - μ) ^ (2 : ℕ)) / (δ ^ (2 : ℕ) * (μ : ℝ) ^ (2 : ℕ)) := by
        rw [one_le_div hden]
        exact hsq
      have hMassNonneg : 0 ≤ poissonMass μ n := measureReal_nonneg
      simp [tail, bound, h]
      calc
        poissonMass μ n
          = 1 * poissonMass μ n := by ring
        _ ≤ ((((n : ℝ) - μ) ^ (2 : ℕ)) / (δ ^ (2 : ℕ) * (μ : ℝ) ^ (2 : ℕ))) *
            poissonMass μ n := by
              exact mul_le_mul_of_nonneg_right hscale hMassNonneg
        _ = ((((n : ℝ) - μ) ^ (2 : ℕ)) * poissonMass μ n) /
              (δ ^ (2 : ℕ) * (μ : ℝ) ^ (2 : ℕ)) := by
              rw [div_eq_mul_inv]
              ring_nf
    · have hBoundNonneg : 0 ≤ bound n := by
        exact div_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg) hden.le
      simpa [tail, h] using hBoundNonneg
  calc
    ∑' n : ℕ, (if δ * (μ : ℝ) ≤ |(n : ℝ) - μ| then poissonMass μ n else 0)
      = ∑' n : ℕ, tail n := by rfl
    _ ≤ ∑' n : ℕ, bound n := by
          exact Summable.tsum_le_tsum hTailLeBound hTailSummable hBoundSummable
    _ = (∑' n : ℕ, (((n : ℝ) - μ) ^ (2 : ℕ)) * poissonMass μ n) /
          (δ ^ (2 : ℕ) * (μ : ℝ) ^ (2 : ℕ)) := by
            rw [tsum_div_const]
    _ = (μ : ℝ) / (δ ^ (2 : ℕ) * (μ : ℝ) ^ (2 : ℕ)) := by
          rw [poissonCenteredSecondMoment_eq]
    _ = 1 / (δ ^ (2 : ℕ) * (μ : ℝ)) := by
          field_simp [pow_two, hδ.ne', hμ.ne']

/-- The even Poisson mass at rate `μ` has the closed form
`exp (-μ) cosh μ`. -/
private lemma poissonEvenMass_eq_exp_mul_cosh (μ : ℝ≥0) :
    (∑' n : ℕ, poissonMass μ (2 * n)) = Real.exp (-↑μ) * Real.cosh μ := by
  -- Proof comment: factor out the common exponential term and recognize the remaining even power
  -- series as the standard series of `cosh`.
  calc
    (∑' n : ℕ, poissonMass μ (2 * n))
      = ∑' n : ℕ, Real.exp (-↑μ) * ((μ : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) := by
          refine tsum_congr fun n => ?_
          rw [poissonMass, poissonMeasure_real_singleton]
          ring
    _ = Real.exp (-↑μ) * ∑' n : ℕ, (μ : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by
          rw [tsum_mul_left]
    _ = Real.exp (-↑μ) * Real.cosh μ := by
          rw [Real.cosh_eq_tsum]

/-- The even Poisson mass converges to `1 / 2` as the rate tends to
infinity. -/
private lemma poissonEvenMass_tendsto_half :
    Tendsto (fun μ : ℝ≥0 ↦ ∑' n : ℕ, poissonMass μ (2 * n)) atTop (nhds (1 / 2 : ℝ)) := by
  -- Proof comment: the exact formula `exp (-μ) * cosh μ` reduces the problem to the decay of the
  -- correction term `exp (-2μ)`.
  have hRewrite :
      (fun μ : ℝ≥0 ↦ ∑' n : ℕ, poissonMass μ (2 * n)) =
        fun μ : ℝ≥0 ↦ (1 + Real.exp (-((2 : ℝ) * μ))) / 2 := by
    funext μ
    rw [poissonEvenMass_eq_exp_mul_cosh, Real.cosh_eq]
    have hExpCancel : Real.exp (-↑μ) * Real.exp ↑μ = 1 := by
      rw [← Real.exp_add]
      simp
    have hExpDouble : Real.exp (-↑μ) * Real.exp (-↑μ) = Real.exp (-((2 : ℝ) * μ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (-↑μ) * ((Real.exp ↑μ + Real.exp (-↑μ)) / 2)
        = (Real.exp (-↑μ) * Real.exp ↑μ + Real.exp (-↑μ) * Real.exp (-↑μ)) / 2 := by ring
      _ = (1 + Real.exp (-((2 : ℝ) * μ))) / 2 := by rw [hExpCancel, hExpDouble]
  rw [hRewrite]
  have hExp :
      Tendsto (fun μ : ℝ≥0 ↦ Real.exp (-((2 : ℝ) * μ))) atTop (nhds 0) := by
    have hMul : Tendsto (fun μ : ℝ≥0 ↦ (2 : ℝ) * μ) atTop atTop := by
      exact ((NNReal.tendsto_coe_atTop).2 tendsto_id).const_mul_atTop (by positivity)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hMul
  have hSum : Tendsto (fun μ : ℝ≥0 ↦ (1 : ℝ) + Real.exp (-((2 : ℝ) * μ))) atTop (nhds 1) := by
    simpa using (show Tendsto (fun μ : ℝ≥0 ↦ (1 : ℝ)) atTop (nhds (1 : ℝ)) from tendsto_const_nhds).add hExp
  convert hSum.const_mul (1 / 2 : ℝ) using 1
  · ext μ
    ring
  · ring

/-- The normalized central-binomial factor is bounded by `1`. -/
private lemma centralBinomialReturnProbability_le_one (n : ℕ) :
    ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ≤ 1 := by
  -- Proof comment: `Nat.centralBinom_le_four_pow` is exactly the required numerator bound.
  have hnum : ((Nat.choose (2 * n) n : ℝ)) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast Nat.centralBinom_le_four_pow n
  have hnum' : ((Nat.choose (2 * n) n : ℝ)) ≤ 1 * (4 : ℝ) ^ n := by
    simpa using hnum
  exact (div_le_iff₀ (by positivity)).2 hnum'

/-- A relative window around `μ` forces `n` into the deterministic
interval `[(1 - δ) μ / 2, (1 + δ) μ / 2]`. -/
private lemma centralWindowIndexBounds {δ μ : ℝ} {n : ℕ}
    (_hδ : 0 < δ) (_hδ' : δ < 1) (_hμ : 0 < μ)
    (hwin : |(2 * n : ℝ) - μ| ≤ δ * μ) :
    ((1 - δ) * μ) / 2 ≤ n ∧ (n : ℝ) ≤ ((1 + δ) * μ) / 2 := by
  -- Proof comment: expand the absolute-value inequality into its two linear sides and solve.
  have hleft : -(δ * μ) ≤ (2 * n : ℝ) - μ := (abs_le.mp hwin).1
  have hright : (2 * n : ℝ) - μ ≤ δ * μ := (abs_le.mp hwin).2
  constructor <;> linarith

/-- The even Poisson mass inside the relative window
`|(2 n) - μ| ≤ δ μ`. -/
private def evenCentralWindowMass (δ : ℝ) (μ : ℝ≥0) : ℝ :=
  ∑' n : ℕ, if |(2 * n : ℝ) - μ| ≤ δ * μ then poissonMass μ (2 * n) else 0

/-- The full Poisson mass outside the relative window
`|n - μ| < δ μ`. -/
private def poissonRelativeTailMass (δ : ℝ) (μ : ℝ≥0) : ℝ :=
  ∑' n : ℕ, if δ * μ ≤ |(n : ℝ) - μ| then poissonMass μ n else 0

/-- The full Poisson relative-window tail tends to `0`. -/
private lemma poissonRelativeTailMass_tendsto_zero (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (poissonRelativeTailMass δ) atTop (nhds 0) := by
  -- Proof comment: every tail mass is nonnegative, and for large `μ` the Chebyshev estimate
  -- bounds it by `1 / (δ² μ)`, which tends to `0`.
  have hNonneg : ∀ μ : ℝ≥0, 0 ≤ poissonRelativeTailMass δ μ := by
    intro μ
    unfold poissonRelativeTailMass
    exact tsum_nonneg fun n ↦ by
      split_ifs <;> simp [measureReal_nonneg]
  have hUpper :
      ∀ᶠ μ : ℝ≥0 in atTop, poissonRelativeTailMass δ μ ≤ 1 / (δ ^ (2 : ℕ) * (μ : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with μ hμ
    have hμ' : 0 < (μ : ℝ) := by exact_mod_cast hμ
    simpa [poissonRelativeTailMass] using poissonRelativeWindowTail_le δ μ hδ hμ'
  have hInv :
      Tendsto (fun μ : ℝ≥0 ↦ 1 / (δ ^ (2 : ℕ) * (μ : ℝ))) atTop (nhds 0) := by
    have hcoe : Tendsto (fun μ : ℝ≥0 ↦ (μ : ℝ)) atTop atTop :=
      (NNReal.tendsto_coe_atTop).2 tendsto_id
    have hinv : Tendsto (fun μ : ℝ≥0 ↦ ((μ : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hcoe
    have hconst :
        Tendsto
          (fun μ : ℝ≥0 ↦ (δ ^ (2 : ℕ))⁻¹ * ((μ : ℝ))⁻¹)
          atTop
          (nhds ((δ ^ (2 : ℕ))⁻¹ * 0)) :=
      tendsto_const_nhds.mul hinv
    convert hconst using 1
    · ext μ
      field_simp [hδ.ne']
    · simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInv
    (Eventually.of_forall fun μ ↦ hNonneg μ) hUpper

/-- Once `μ` is large, every index in the relative window is above
any prescribed threshold. -/
private lemma centralWindowEventuallyLargeIndex (δ : ℝ) (N : ℕ)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ μ : ℝ≥0 in atTop, ∀ n : ℕ, |(2 * n : ℝ) - μ| ≤ δ * μ → N ≤ n := by
  let B : ℝ := max 1 (((2 : ℝ) * N) / (1 - δ))
  let Bnn : ℝ≥0 := ⟨B, by
    dsimp [B]
    positivity⟩
  filter_upwards [eventually_ge_atTop Bnn] with μ hμ n hwin
  have hOneSub : 0 < 1 - δ := by linarith
  have hμB : B ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ' : 0 < (μ : ℝ) := by
    have hOne : (1 : ℝ) ≤ (μ : ℝ) := le_trans (le_max_left _ _) hμB
    linarith
  have hLarge : (((2 : ℝ) * N) / (1 - δ)) ≤ (μ : ℝ) := le_trans (le_max_right _ _) hμB
  have hIndexLower := (centralWindowIndexBounds hδ hδ' hμ' hwin).1
  have hNreal : (N : ℝ) ≤ (n : ℝ) := by
    have hScaled : (2 : ℝ) * N ≤ (1 - δ) * (μ : ℝ) := by
      have hTmp := hLarge
      field_simp [hOneSub.ne'] at hTmp
      linarith
    linarith
  exact_mod_cast hNreal

/-- On the relative window, the ratio `sqrt μ / sqrt n` is trapped
between the deterministic endpoints coming from the window geometry. -/
private lemma centralWindowSqrtRatioBounds {δ : ℝ} {μ : ℝ≥0} {n : ℕ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hμ : 0 < (μ : ℝ)) (hn : 0 < n)
    (hwin : |(2 * n : ℝ) - μ| ≤ δ * μ) :
    Real.sqrt (2 / (1 + δ)) ≤ Real.sqrt μ / Real.sqrt n ∧
      Real.sqrt μ / Real.sqrt n ≤ Real.sqrt (2 / (1 - δ)) := by
  -- Proof comment: the window inequality gives deterministic bounds on `n`, hence on `μ / n`;
  -- taking square roots transports those bounds to `sqrt μ / sqrt n`.
  have hBounds := centralWindowIndexBounds hδ hδ' hμ hwin
  have hUpperIndex : (n : ℝ) ≤ ((1 + δ) * (μ : ℝ)) / 2 := hBounds.2
  have hLowerIndex : ((1 - δ) * (μ : ℝ)) / 2 ≤ (n : ℝ) := hBounds.1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hOneAdd : 0 < 1 + δ := by linarith
  have hOneSub : 0 < 1 - δ := by linarith
  have hLowerRatio : 2 / (1 + δ) ≤ (μ : ℝ) / n := by
    field_simp [hOneAdd.ne', hn'.ne']
    linarith
  have hUpperRatio : (μ : ℝ) / n ≤ 2 / (1 - δ) := by
    field_simp [hOneSub.ne', hn'.ne']
    linarith
  constructor
  · rw [← Real.sqrt_div (le_of_lt hμ) (n : ℝ)]
    exact Real.sqrt_le_sqrt hLowerRatio
  · rw [← Real.sqrt_div (le_of_lt hμ) (n : ℝ)]
    exact Real.sqrt_le_sqrt hUpperRatio

/-- The one-dimensional central-binomial asymptotic can be converted
to a uniform two-sided threshold statement. -/
private lemma centralBinomialReturnProbability_eventuallyBounds (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N,
      1 / Real.sqrt Real.pi - η ≤
          Real.sqrt n * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ∧
        Real.sqrt n * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ≤
          1 / Real.sqrt Real.pi + η := by
  -- Proof comment: translate convergence to `1 / √π` into an eventual metric band of radius `η`.
  rcases Metric.tendsto_atTop.1 Real.tendsto_sqrt_mul_centralBinom_div_four_pow η hη with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hDist := hN n hn
  rw [Real.dist_eq, abs_lt] at hDist
  constructor <;> linarith

/-- The scaled central-binomial factor is uniformly trapped on every
fixed relative Poisson window once `μ` is large enough. -/
private lemma centralWindowScaledBounds (δ η : ℝ)
    (hδ : 0 < δ) (hδ' : δ < 1) (hη : 0 < η) :
    ∀ᶠ μ : ℝ≥0 in atTop, ∀ n : ℕ, |(2 * n : ℝ) - μ| ≤ δ * μ →
      Real.sqrt (2 / (1 + δ)) * (1 / Real.sqrt Real.pi - η) ≤
          Real.sqrt μ * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ∧
        Real.sqrt μ * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ≤
          Real.sqrt (2 / (1 - δ)) * (1 / Real.sqrt Real.pi + η) := by
  -- Proof comment: extract a threshold in `n` from the central-binomial limit, then use the
  -- window geometry to guarantee every window index lies beyond that threshold.
  rcases centralBinomialReturnProbability_eventuallyBounds η hη with ⟨N, hN⟩
  have hLargeIndex := centralWindowEventuallyLargeIndex δ (max N 1) hδ hδ'
  filter_upwards [hLargeIndex, eventually_ge_atTop (1 : ℝ≥0)] with μ hμ hμge n hwin
  let c : ℝ := (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n
  have hnGe : max N 1 ≤ n := hμ n hwin
  have hn : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 1) (le_trans (Nat.le_max_right _ _) hnGe)
  have hCore := hN n (le_trans (Nat.le_max_left _ _) hnGe)
  have hμpos : 0 < (μ : ℝ) := by
    have hμge' : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμge
    linarith
  have hRatio := centralWindowSqrtRatioBounds hδ hδ' hμpos hn hwin
  rcases hCore with ⟨hCoreLower, hCoreUpper⟩
  rcases hRatio with ⟨hRatioLower, hRatioUpper⟩
  have hCNonneg : 0 ≤ c := by
    refine div_nonneg ?_ ?_
    · positivity
    · positivity
  have hCoreNonneg : 0 ≤ Real.sqrt n * c := mul_nonneg (Real.sqrt_nonneg _) hCNonneg
  have hRatioNonneg : 0 ≤ Real.sqrt μ / Real.sqrt n := by
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hSplit :
      Real.sqrt μ * c = (Real.sqrt μ / Real.sqrt n) * (Real.sqrt n * c) := by
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := by
      exact Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    field_simp [hsqrt_ne]
  constructor
  · -- Proof comment: if the lower central-binomial band is negative, the claim is automatic;
    -- otherwise multiply the lower ratio bound by the lower central-binomial band.
    by_cases hLowerConst : 0 ≤ 1 / Real.sqrt Real.pi - η
    · rw [hSplit]
      exact mul_le_mul hRatioLower hCoreLower hLowerConst hRatioNonneg
    · have hLeftNonpos :
        Real.sqrt (2 / (1 + δ)) * (1 / Real.sqrt Real.pi - η) ≤ 0 := by
        have hSqrtNonneg : 0 ≤ Real.sqrt (2 / (1 + δ)) := Real.sqrt_nonneg _
        nlinarith
      have hRightNonneg : 0 ≤ Real.sqrt μ * c := mul_nonneg (Real.sqrt_nonneg _) hCNonneg
      exact le_trans hLeftNonpos hRightNonneg
  · -- Proof comment: the upper band uses only nonnegative factors, so monotonicity of
    -- multiplication applies directly after splitting off `sqrt μ / sqrt n`.
    rw [hSplit]
    exact mul_le_mul hRatioUpper hCoreUpper hCoreNonneg (by positivity)

/-- The full even Poisson mass is controlled by the window mass plus
the full relative tail mass. -/
private lemma evenMass_le_windowMass_add_tailMass (δ : ℝ) (μ : ℝ≥0) :
    (∑' n : ℕ, poissonMass μ (2 * n)) ≤ evenCentralWindowMass δ μ + poissonRelativeTailMass δ μ := by
  -- Proof comment: each even summand either lies inside the window or contributes to the full
  -- Poisson tail at the same even index; summing gives the comparison.
  let window : ℕ → ℝ := fun n ↦
    if |(2 * n : ℝ) - μ| ≤ δ * μ then poissonMass μ (2 * n) else 0
  let tail : ℕ → ℝ := fun n ↦
    if δ * μ ≤ |(n : ℝ) - μ| then poissonMass μ n else 0
  have hEvenSummable : Summable (fun n : ℕ ↦ poissonMass μ (2 * n)) := by
    refine Summable.comp_injective (f := poissonMass μ) (i := fun n : ℕ ↦ 2 * n)
      (hasSum_poissonMass μ).summable ?_
    intro a b hab
    change 2 * a = 2 * b at hab
    omega
  have hWindowSummable : Summable window := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by
        by_cases h : |(2 * n : ℝ) - μ| ≤ δ * μ
        · simp [window, h, measureReal_nonneg]
        · simp [window, h])
      (fun n ↦ by
        by_cases h : |(2 * n : ℝ) - μ| ≤ δ * μ
        · simp [window, h]
        · simp [window, h, measureReal_nonneg])
      hEvenSummable
  have hTailSummable : Summable tail := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by
        by_cases h : δ * μ ≤ |(n : ℝ) - μ|
        · simp [tail, h, measureReal_nonneg]
        · simp [tail, h])
      (fun n ↦ by
        by_cases h : δ * μ ≤ |(n : ℝ) - μ|
        · simp [tail, h]
        · simp [tail, h, measureReal_nonneg])
      (hasSum_poissonMass μ).summable
  have hTailEvenSummable : Summable (fun n : ℕ ↦ tail (2 * n)) :=
    Summable.comp_injective hTailSummable (by
      intro a b hab
      omega)
  have hPointwise : ∀ n : ℕ, poissonMass μ (2 * n) ≤ window n + tail (2 * n) := by
    intro n
    by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
    · have hTailNonneg : 0 ≤ tail (2 * n) := by
        unfold tail
        split_ifs <;> simp [measureReal_nonneg]
      simp [window, hwin]
      linarith
    · have htail : δ * μ ≤ |(2 * n : ℝ) - μ| := (lt_of_not_ge hwin).le
      simp [window, tail, hwin, htail]
  calc
    (∑' n : ℕ, poissonMass μ (2 * n))
      ≤ ∑' n : ℕ, (window n + tail (2 * n)) := by
          exact Summable.tsum_le_tsum hPointwise hEvenSummable (hWindowSummable.add hTailEvenSummable)
    _ = (∑' n : ℕ, window n) + ∑' n : ℕ, tail (2 * n) := by
          rw [(hWindowSummable.tsum_add hTailEvenSummable)]
    _ ≤ (∑' n : ℕ, window n) + ∑' n : ℕ, tail n := by
          have hTailComp :
              ∑' n : ℕ, tail (2 * n) ≤ ∑' n : ℕ, tail n := by
            simpa only [Function.comp_def] using
              (tsum_comp_le_tsum_of_inj (f := tail) hTailSummable
                (fun a ↦ by
                  unfold tail
                  split_ifs <;> simp [measureReal_nonneg])
                (show Function.Injective (fun a : ℕ ↦ 2 * a) by
                  intro a b hab
                  have hEq : a + a = b + b := by simpa [two_mul] using hab
                  omega))
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_left hTailComp (∑' n : ℕ, window n)
    _ = evenCentralWindowMass δ μ + poissonRelativeTailMass δ μ := by
          simp [evenCentralWindowMass, poissonRelativeTailMass, window, tail]

/-- The even Poisson mass inside the central relative window still
converges to `1 / 2`. -/
private lemma poissonEvenCentralWindowMass_tendsto_half (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    Tendsto (evenCentralWindowMass δ) atTop (nhds (1 / 2 : ℝ)) := by
  -- Proof comment: the window mass sits below the full even mass and above it up to the vanishing
  -- full Poisson tail outside the relative window.
  let evenMass : ℝ≥0 → ℝ := fun μ ↦ ∑' n : ℕ, poissonMass μ (2 * n)
  have hEven : Tendsto evenMass atTop (nhds (1 / 2 : ℝ)) := poissonEvenMass_tendsto_half
  have hTail : Tendsto (poissonRelativeTailMass δ) atTop (nhds 0) :=
    poissonRelativeTailMass_tendsto_zero δ hδ
  have hLower :
      ∀ μ : ℝ≥0, evenMass μ - poissonRelativeTailMass δ μ ≤ evenCentralWindowMass δ μ := by
    intro μ
    have hCompare := evenMass_le_windowMass_add_tailMass δ μ
    linarith
  have hUpper :
      ∀ μ : ℝ≥0, evenCentralWindowMass δ μ ≤ evenMass μ := by
    intro μ
    let window : ℕ → ℝ := fun n ↦
      if |(2 * n : ℝ) - μ| ≤ δ * μ then poissonMass μ (2 * n) else 0
    have hEvenSummable : Summable (fun n : ℕ ↦ poissonMass μ (2 * n)) := by
      refine Summable.comp_injective (f := poissonMass μ) (i := fun n : ℕ ↦ 2 * n)
        (hasSum_poissonMass μ).summable ?_
      intro a b hab
      change 2 * a = 2 * b at hab
      omega
    have hWindowSummable : Summable window := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ by
          by_cases h : |(2 * n : ℝ) - μ| ≤ δ * μ
          · simp [window, h, measureReal_nonneg]
          · simp [window, h])
        (fun n ↦ by
          by_cases h : |(2 * n : ℝ) - μ| ≤ δ * μ
          · simp [window, h]
          · simp [window, h, measureReal_nonneg])
        hEvenSummable
    simpa [evenMass, evenCentralWindowMass, window] using
      (Summable.tsum_le_tsum
        (fun n ↦ by
          by_cases h : |(2 * n : ℝ) - μ| ≤ δ * μ
          · simp [window, h]
          · simp [window, h, measureReal_nonneg])
        hWindowSummable
        hEvenSummable)
  have hLowerTendsto :
      Tendsto (fun μ : ℝ≥0 ↦ evenMass μ - poissonRelativeTailMass δ μ) atTop (nhds (1 / 2 : ℝ)) := by
    simpa using hEven.sub hTail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLowerTendsto hEven hLower hUpper

/-- The even-Poisson central-binomial series is summable because the
central-binomial factor is bounded by `1`. -/
private lemma summableEvenPoissonCentralBinomialSeries (μ : ℝ≥0) :
    Summable
      (fun n : ℕ ↦
        poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)) := by
  -- Proof comment: dominate the weighted even series by the even Poisson mass series using the
  -- deterministic bound `centralBinomialReturnProbability_le_one`.
  have hEven : Summable (fun n : ℕ ↦ poissonMass μ (2 * n)) := by
    refine Summable.comp_injective (f := poissonMass μ) (i := fun n : ℕ ↦ 2 * n)
      (hasSum_poissonMass μ).summable ?_
    intro a b hab
    change 2 * a = 2 * b at hab
    omega
  refine Summable.of_nonneg_of_le
    (fun n ↦ by
      refine mul_nonneg measureReal_nonneg ?_
      refine div_nonneg ?_ ?_
      · positivity
      · positivity)
    (fun n ↦ by
      have hCoeff := centralBinomialReturnProbability_le_one n
      have hMassNonneg : 0 ≤ poissonMass μ (2 * n) := measureReal_nonneg
      calc
        poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
          ≤ poissonMass μ (2 * n) * 1 := by
              exact mul_le_mul_of_nonneg_left hCoeff hMassNonneg
        _ = poissonMass μ (2 * n) := by ring)
    hEven

/-- After summing over the central relative window, the scaled
contribution is trapped between the deterministic window constants times the window mass. -/
private lemma scaledCentralWindowContribution_bounds (δ η : ℝ)
    (hδ : 0 < δ) (hδ' : δ < 1) (hη : 0 < η) :
    ∀ᶠ μ : ℝ≥0 in atTop,
      (Real.sqrt (2 / (1 + δ)) * (1 / Real.sqrt Real.pi - η) * evenCentralWindowMass δ μ
        ≤
          Real.sqrt μ *
            (∑' n : ℕ,
              if |(2 * n : ℝ) - μ| ≤ δ * μ then
                poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
              else 0)) ∧
      (Real.sqrt μ *
            (∑' n : ℕ,
            if |(2 * n : ℝ) - μ| ≤ δ * μ then
              poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
            else 0
            ) ≤ Real.sqrt (2 / (1 - δ)) * (1 / Real.sqrt Real.pi + η) * evenCentralWindowMass δ μ) := by
  -- Proof comment: sum the eventual pointwise window bounds from
  -- `centralWindowScaledBounds` against the nonnegative Poisson weights and rewrite both series
  -- via `evenCentralWindowMass`.
  filter_upwards [centralWindowScaledBounds δ η hδ hδ' hη] with μ hμ
  let windowMass : ℕ → ℝ := fun n ↦
    if |(2 * n : ℝ) - μ| ≤ δ * μ then poissonMass μ (2 * n) else 0
  let windowContribution : ℕ → ℝ := fun n ↦
    if |(2 * n : ℝ) - μ| ≤ δ * μ then
      poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
    else 0
  let lowerConst : ℝ := Real.sqrt (2 / (1 + δ)) * (1 / Real.sqrt Real.pi - η)
  let upperConst : ℝ := Real.sqrt (2 / (1 - δ)) * (1 / Real.sqrt Real.pi + η)
  have hEvenSummable : Summable (fun n : ℕ ↦ poissonMass μ (2 * n)) := by
    refine Summable.comp_injective (f := poissonMass μ) (i := fun n : ℕ ↦ 2 * n)
      (hasSum_poissonMass μ).summable ?_
    intro a b hab
    change 2 * a = 2 * b at hab
    omega
  have hMassSummable : Summable windowMass := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by
        by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
        · simp [windowMass, hwin, measureReal_nonneg]
        · simp [windowMass, hwin])
      (fun n ↦ by
        by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
        · simp [windowMass, hwin]
        · simp [windowMass, hwin, measureReal_nonneg])
      hEvenSummable
  have hContributionSummable : Summable windowContribution := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by
        by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
        · have hCoeffNonneg :
            0 ≤ ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
              refine div_nonneg ?_ ?_
              · positivity
              · positivity
          simp [windowContribution, hwin, mul_nonneg measureReal_nonneg hCoeffNonneg]
        · simp [windowContribution, hwin])
      (fun n ↦ by
        by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
        · simpa [windowContribution, hwin] using
            le_rfl
              (poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n))
        · have hTermNonneg :
            0 ≤ poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
              refine mul_nonneg measureReal_nonneg ?_
              refine div_nonneg ?_ ?_
              · positivity
              · positivity
          simpa [windowContribution, hwin] using hTermNonneg)
      (summableEvenPoissonCentralBinomialSeries μ)
  have hLowerPointwise :
      ∀ n : ℕ, lowerConst * windowMass n ≤ Real.sqrt μ * windowContribution n := by
    intro n
    by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
    · rcases hμ n hwin with ⟨hLower, _⟩
      have hMassNonneg : 0 ≤ poissonMass μ (2 * n) := measureReal_nonneg
      have hwin' : |(n : ℝ) * 2 - μ| ≤ δ * μ := by
        simpa [two_mul, mul_comm, mul_left_comm, mul_assoc] using hwin
      have hsqrtDiv : Real.sqrt (2 / (1 + δ)) = Real.sqrt 2 / Real.sqrt (1 + δ) := by
        rw [Real.sqrt_div (by positivity)]
      have hMul := mul_le_mul_of_nonneg_right hLower hMassNonneg
      rw [hsqrtDiv] at hMul
      simpa [windowMass, windowContribution, lowerConst, hwin', mul_assoc, mul_comm,
        mul_left_comm] using hMul
    · simp [windowMass, windowContribution, lowerConst, hwin]
  have hUpperPointwise :
      ∀ n : ℕ, Real.sqrt μ * windowContribution n ≤ upperConst * windowMass n := by
    intro n
    by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
    · rcases hμ n hwin with ⟨_, hUpper⟩
      have hMassNonneg : 0 ≤ poissonMass μ (2 * n) := measureReal_nonneg
      have hwin' : |(n : ℝ) * 2 - μ| ≤ δ * μ := by
        simpa [two_mul, mul_comm, mul_left_comm, mul_assoc] using hwin
      have hsqrtDiv : Real.sqrt (2 / (1 - δ)) = Real.sqrt 2 / Real.sqrt (1 - δ) := by
        rw [Real.sqrt_div (by positivity)]
      have hMul := mul_le_mul_of_nonneg_right hUpper hMassNonneg
      rw [hsqrtDiv] at hMul
      simpa [windowMass, windowContribution, upperConst, hwin', mul_assoc, mul_comm,
        mul_left_comm] using hMul
    · simp [windowMass, windowContribution, upperConst, hwin]
  constructor
  · calc
      lowerConst * evenCentralWindowMass δ μ
        = lowerConst * ∑' n : ℕ, windowMass n := by
            simp [evenCentralWindowMass, windowMass, lowerConst]
      _ = ∑' n : ℕ, lowerConst * windowMass n := by
            rw [← tsum_mul_left]
      _ ≤ ∑' n : ℕ, Real.sqrt μ * windowContribution n := by
            exact Summable.tsum_le_tsum hLowerPointwise
              (hMassSummable.mul_left lowerConst)
              (hContributionSummable.mul_left _)
      _ = Real.sqrt μ * ∑' n : ℕ, windowContribution n := by
            rw [tsum_mul_left]
      _ =
          Real.sqrt μ *
            (∑' n : ℕ,
              if |(2 * n : ℝ) - μ| ≤ δ * μ then
                poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
              else 0) := by
                simp [windowContribution]
  · calc
      Real.sqrt μ *
          (∑' n : ℕ,
            if |(2 * n : ℝ) - μ| ≤ δ * μ then
              poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
            else 0)
        = ∑' n : ℕ, Real.sqrt μ * windowContribution n := by
            rw [tsum_mul_left]
      _ ≤ ∑' n : ℕ, upperConst * windowMass n := by
            exact Summable.tsum_le_tsum hUpperPointwise
              (hContributionSummable.mul_left _)
              (hMassSummable.mul_left upperConst)
      _ = upperConst * ∑' n : ℕ, windowMass n := by
            rw [tsum_mul_left]
      _ = upperConst * evenCentralWindowMass δ μ := by
            simp [evenCentralWindowMass, windowMass, upperConst]

/-- The scaled contribution outside the central window is bounded by
the explicit Poisson tail estimate `1 / (δ² √μ)`. -/
private lemma scaledComplementContribution_le (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ μ : ℝ≥0 in atTop,
      (Real.sqrt μ *
          (∑' n : ℕ,
            if |(2 * n : ℝ) - μ| ≤ δ * μ then
              0
            else
              poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
          ) ≤ 1 / (δ ^ (2 : ℕ) * Real.sqrt μ)) := by
  -- Proof comment: dominate the off-window even series by the full Poisson relative tail, then
  -- use the Chebyshev tail estimate together with the identity
  -- `sqrt μ / (δ² μ) = 1 / (δ² sqrt μ)`.
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with μ hμ
  let complementTerm : ℕ → ℝ := fun n ↦
    if |(2 * n : ℝ) - μ| ≤ δ * μ then
      0
    else
      poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
  let tail : ℕ → ℝ := fun n ↦
    if δ * μ ≤ |(n : ℝ) - μ| then poissonMass μ n else 0
  have hμ' : 0 < (μ : ℝ) := by
    exact_mod_cast hμ
  have hComplementSummable : Summable complementTerm := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by
        by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
        · simp [complementTerm, hwin]
        · have hCoeffNonneg :
            0 ≤ ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
              refine div_nonneg ?_ ?_
              · positivity
              · positivity
          simp [complementTerm, hwin, mul_nonneg measureReal_nonneg hCoeffNonneg])
      (fun n ↦ by
        by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
        · have hTermNonneg :
            0 ≤ poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
              refine mul_nonneg measureReal_nonneg ?_
              refine div_nonneg ?_ ?_
              · positivity
              · positivity
          simpa [complementTerm, hwin] using hTermNonneg
        · simpa [complementTerm, hwin] using
            le_rfl (poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)))
      (summableEvenPoissonCentralBinomialSeries μ)
  have hTailSummable : Summable tail := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by
        by_cases htail : δ * μ ≤ |(n : ℝ) - μ|
        · simp [tail, htail, measureReal_nonneg]
        · simp [tail, htail])
      (fun n ↦ by
        by_cases htail : δ * μ ≤ |(n : ℝ) - μ|
        · simp [tail, htail]
        · simp [tail, htail, measureReal_nonneg])
      (hasSum_poissonMass μ).summable
  have hTailEvenSummable : Summable (fun n : ℕ ↦ tail (2 * n)) :=
    Summable.comp_injective hTailSummable (by
      intro a b hab
      omega)
  have hPointwise : ∀ n : ℕ, complementTerm n ≤ tail (2 * n) := by
    intro n
    by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
    · have hTailNonneg : 0 ≤ tail (2 * n) := by
        unfold tail
        split_ifs <;> simp [measureReal_nonneg]
      simpa [complementTerm, hwin] using hTailNonneg
    · have htail : δ * μ ≤ |(2 * n : ℝ) - μ| := (lt_of_not_ge hwin).le
      have hMassNonneg : 0 ≤ poissonMass μ (2 * n) := measureReal_nonneg
      calc
        complementTerm n
          = poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
              simp [complementTerm, hwin]
        _ ≤ poissonMass μ (2 * n) * 1 := by
              exact mul_le_mul_of_nonneg_left
                (centralBinomialReturnProbability_le_one n) hMassNonneg
        _ = tail (2 * n) := by
              simp [tail, htail]
  have hSeriesLe :
      ∑' n : ℕ, complementTerm n ≤ poissonRelativeTailMass δ μ := by
    calc
      ∑' n : ℕ, complementTerm n ≤ ∑' n : ℕ, tail (2 * n) := by
            exact Summable.tsum_le_tsum hPointwise hComplementSummable hTailEvenSummable
      _ ≤ ∑' n : ℕ, tail n := by
            simpa only [Function.comp_def] using
              (tsum_comp_le_tsum_of_inj (f := tail) hTailSummable
                (fun a ↦ by
                  unfold tail
                  split_ifs <;> simp [measureReal_nonneg])
                (show Function.Injective (fun a : ℕ ↦ 2 * a) by
                  intro a b hab
                  have hEq : a + a = b + b := by simpa [two_mul] using hab
                  omega))
      _ = poissonRelativeTailMass δ μ := by
            simp [poissonRelativeTailMass, tail]
  have hTailBound :
      poissonRelativeTailMass δ μ ≤ 1 / (δ ^ (2 : ℕ) * (μ : ℝ)) := by
    simpa [poissonRelativeTailMass] using poissonRelativeWindowTail_le δ μ hδ hμ'
  have hSqrtNe : Real.sqrt (μ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hμ'
  have hSqrtSq : Real.sqrt (μ : ℝ) * Real.sqrt (μ : ℝ) = (μ : ℝ) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (μ : ℝ) by positivity)]
  calc
    Real.sqrt μ *
        (∑' n : ℕ,
          if |(2 * n : ℝ) - μ| ≤ δ * μ then
            0
          else
            poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n))
      = Real.sqrt μ * ∑' n : ℕ, complementTerm n := by
          simp [complementTerm]
    _ ≤ Real.sqrt μ * poissonRelativeTailMass δ μ := by
          exact mul_le_mul_of_nonneg_left hSeriesLe (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt μ * (1 / (δ ^ (2 : ℕ) * (μ : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hTailBound (Real.sqrt_nonneg _)
    _ = Real.sqrt μ / (δ ^ (2 : ℕ) * (μ : ℝ)) := by ring
    _ = 1 / (δ ^ (2 : ℕ) * Real.sqrt μ) := by
          have hInvSqrt : Real.sqrt μ / (μ : ℝ) = 1 / Real.sqrt μ := by
            -- Proof comment: replace `μ` by `√μ * √μ` and cancel one square-root factor.
            have hμeq : (μ : ℝ) = Real.sqrt (μ : ℝ) * Real.sqrt (μ : ℝ) := by
              simpa [pow_two] using (Real.sq_sqrt (show 0 ≤ (μ : ℝ) by positivity)).symm
            rw [hμeq]
            field_simp [hSqrtNe]
            simp [Real.sqrt_sq_eq_abs, Real.sqrt_nonneg]
          have hEq :
              Real.sqrt μ / (δ ^ (2 : ℕ) * (μ : ℝ)) =
                (1 / (δ ^ (2 : ℕ))) * (Real.sqrt μ / (μ : ℝ)) := by
            field_simp [pow_two, hδ.ne']
          rw [hEq, hInvSqrt]
          field_simp [pow_two, hδ.ne', hSqrtNe]

/-- The explicit complement bound `1 / (δ² √μ)` tends to `0`
as `μ → ∞`. -/
private lemma scaledComplementBound_tendsto_zero (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun μ : ℝ≥0 ↦ 1 / (δ ^ (2 : ℕ) * Real.sqrt μ)) atTop (nhds 0) := by
  -- Proof comment: `√μ → ∞`, so its reciprocal tends to `0`, and the fixed factor `δ⁻²`
  -- does not change the limit.
  have hcoe : Tendsto (fun μ : ℝ≥0 ↦ (μ : ℝ)) atTop atTop :=
    (NNReal.tendsto_coe_atTop).2 tendsto_id
  have hsqrt : Tendsto (fun μ : ℝ≥0 ↦ Real.sqrt μ) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hcoe
  have hinv : Tendsto (fun μ : ℝ≥0 ↦ (Real.sqrt μ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hScaled :
      Tendsto
        (fun μ : ℝ≥0 ↦ (δ ^ (2 : ℕ))⁻¹ * (Real.sqrt μ)⁻¹)
        atTop
        (nhds ((δ ^ (2 : ℕ))⁻¹ * 0)) :=
    tendsto_const_nhds.mul hinv
  convert hScaled using 1
  · ext μ
    field_simp [hδ.ne']
  · simp

/-- The even-Poisson central-binomial series multiplied by the square root of the rate. -/
private def scaledEvenPoissonCentralBinomialSeries (μ : ℝ≥0) : ℝ :=
  Real.sqrt μ *
    (∑' n : ℕ,
      poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n))

/-- The scaled even-Poisson central-binomial series is nonnegative
termwise. -/
private lemma scaledEvenPoissonCentralBinomialSeries_nonneg (μ : ℝ≥0) :
    0 ≤ scaledEvenPoissonCentralBinomialSeries μ := by
  -- Proof comment: every coefficient in the defining series is nonnegative, and the prefactor
  -- `√μ` is nonnegative as well.
  dsimp [scaledEvenPoissonCentralBinomialSeries]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  exact tsum_nonneg fun n ↦ by
    refine mul_nonneg measureReal_nonneg ?_
    refine div_nonneg ?_ ?_
    · positivity
    · positivity

/-- The full even-Poisson central-binomial series splits into its
central-window and complement contributions. -/
private lemma scaledEvenPoissonCentralBinomialSeries_split (δ : ℝ) (μ : ℝ≥0) :
    scaledEvenPoissonCentralBinomialSeries μ
      =
        Real.sqrt μ *
            (∑' n : ℕ,
              if |(2 * n : ℝ) - μ| ≤ δ * μ then
                poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
              else 0) +
          Real.sqrt μ *
            (∑' n : ℕ,
              if |(2 * n : ℝ) - μ| ≤ δ * μ then
                0
              else
                poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)) := by
  -- Proof comment: each summand is the sum of its inside-window and outside-window pieces, and
  -- both pieces are summable by domination with the full even series.
  let centralTerm : ℕ → ℝ := fun n ↦
    if |(2 * n : ℝ) - μ| ≤ δ * μ then
      poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
    else 0
  let complementTerm : ℕ → ℝ := fun n ↦
    if |(2 * n : ℝ) - μ| ≤ δ * μ then
      0
    else
      poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
  have hCentralSummable : Summable centralTerm := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by
        by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
        · have hCoeffNonneg :
            0 ≤ ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
              refine div_nonneg ?_ ?_
              · positivity
              · positivity
          simp [centralTerm, hwin, mul_nonneg measureReal_nonneg hCoeffNonneg]
        · simp [centralTerm, hwin])
      (fun n ↦ by
        by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
        · simpa [centralTerm, hwin] using
            le_rfl (poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n))
        · have hCoeffNonneg :
            0 ≤ poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
              refine mul_nonneg measureReal_nonneg ?_
              refine div_nonneg ?_ ?_
              · positivity
              · positivity
          simpa [centralTerm, hwin] using hCoeffNonneg)
      (summableEvenPoissonCentralBinomialSeries μ)
  have hComplementSummable : Summable complementTerm := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by
        by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
        · simp [complementTerm, hwin]
        · have hCoeffNonneg :
            0 ≤ ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
              refine div_nonneg ?_ ?_
              · positivity
              · positivity
          simp [complementTerm, hwin, mul_nonneg measureReal_nonneg hCoeffNonneg]
      )
      (fun n ↦ by
        by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
        · have hCoeffNonneg :
            0 ≤ poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
              refine mul_nonneg measureReal_nonneg ?_
              refine div_nonneg ?_ ?_
              · positivity
              · positivity
          simpa [complementTerm, hwin] using hCoeffNonneg
        · simpa [complementTerm, hwin] using
            le_rfl (poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)))
      (summableEvenPoissonCentralBinomialSeries μ)
  calc
    scaledEvenPoissonCentralBinomialSeries μ
      = Real.sqrt μ *
          (∑' n : ℕ,
            poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)) := by
          rfl
    _ = Real.sqrt μ * ∑' n : ℕ, (centralTerm n + complementTerm n) := by
          congr 1
          refine tsum_congr fun n ↦ ?_
          by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
          · simp [centralTerm, complementTerm, hwin]
          · simp [centralTerm, complementTerm, hwin]
    _ = Real.sqrt μ * ((∑' n : ℕ, centralTerm n) + ∑' n : ℕ, complementTerm n) := by
          rw [hCentralSummable.tsum_add hComplementSummable]
    _ =
        Real.sqrt μ *
            (∑' n : ℕ,
              if |(2 * n : ℝ) - μ| ≤ δ * μ then
                poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
              else 0) +
          Real.sqrt μ *
            (∑' n : ℕ,
              if |(2 * n : ℝ) - μ| ≤ δ * μ then
                0
              else
                poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)) := by
          simp [centralTerm, complementTerm, mul_add]

/-- The scaled complement contribution is nonnegative. -/
private lemma scaledComplementContribution_nonneg (δ : ℝ) (μ : ℝ≥0) :
    0 ≤
      Real.sqrt μ *
        (∑' n : ℕ,
          if |(2 * n : ℝ) - μ| ≤ δ * μ then
            0
          else
            poissonMass μ (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)) := by
  -- Proof comment: the off-window series is termwise nonnegative, so multiplying it by `√μ`
  -- preserves nonnegativity.
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  exact tsum_nonneg fun n ↦ by
    by_cases hwin : |(2 * n : ℝ) - μ| ≤ δ * μ
    · simp [hwin]
    · have hCoeffNonneg :
        0 ≤ ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
          refine div_nonneg ?_ ?_
          · positivity
          · positivity
      simpa [hwin] using mul_nonneg measureReal_nonneg hCoeffNonneg

/-- The reciprocal window-width sequence used to squeeze the scaled
series. -/
private def asymptoticWindowWidth (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 2)

/-- The lower squeezing constants for the scaled series. -/
private def scaledEvenPoissonLowerApprox (k : ℕ) : ℝ :=
  Real.sqrt (2 / (1 + asymptoticWindowWidth k)) *
    (1 / Real.sqrt Real.pi - asymptoticWindowWidth k) * (1 / 2 : ℝ)

/-- The upper squeezing constants for the scaled series. -/
private def scaledEvenPoissonUpperApprox (k : ℕ) : ℝ :=
  Real.sqrt (2 / (1 - asymptoticWindowWidth k)) *
    (1 / Real.sqrt Real.pi + asymptoticWindowWidth k) * (1 / 2 : ℝ)

/-- The reciprocal window-width sequence is positive. -/
private lemma asymptoticWindowWidth_pos (k : ℕ) :
    0 < asymptoticWindowWidth k := by
  -- Proof comment: the denominator is at least `2`, so its reciprocal is positive.
  dsimp [asymptoticWindowWidth]
  positivity

/-- The reciprocal window-width sequence is bounded above by `1`. -/
private lemma asymptoticWindowWidth_lt_one (k : ℕ) :
    asymptoticWindowWidth k < 1 := by
  -- Proof comment: the denominator is strictly larger than `1`, so its reciprocal is below `1`.
  have hKtwo : (1 : ℝ) < (k : ℝ) + 2 := by
    have hKnonneg : (0 : ℝ) ≤ k := by positivity
    nlinarith
  dsimp [asymptoticWindowWidth]
  simpa [one_div] using inv_lt_one_of_one_lt₀ hKtwo

/-- The reciprocal window-width sequence tends to `0`. -/
private lemma asymptoticWindowWidth_tendsto_zero :
    Tendsto asymptoticWindowWidth atTop (nhds 0) := by
  -- Proof comment: `1 / (k + 2)` is a shifted reciprocal sequence.
  convert ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2))
    using 1
  ext k
  simp [asymptoticWindowWidth, one_div]

/-- The lower squeezing constants converge to `1 / √(2π)`. -/
private lemma scaledEvenPoissonLowerApprox_tendsto :
    Tendsto scaledEvenPoissonLowerApprox atTop
      (nhds ((Real.sqrt 2 * (1 / Real.sqrt Real.pi)) * (1 / 2 : ℝ))) := by
  -- Proof comment: compose the reciprocal window-width limit with the continuous lower-bound
  -- formula in the window parameter.
  let lowerFun : ℝ → ℝ := fun x ↦
    Real.sqrt (2 / (1 + x)) * (1 / Real.sqrt Real.pi - x) * (1 / 2 : ℝ)
  have hLowerFunTendsto :
      Tendsto lowerFun (nhds 0)
        (nhds ((Real.sqrt 2 * (1 / Real.sqrt Real.pi)) * (1 / 2 : ℝ))) := by
    have hRatio : ContinuousAt (fun x : ℝ ↦ 2 / (1 + x)) 0 := by
      exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    have hSqrt : ContinuousAt (fun x : ℝ ↦ Real.sqrt (2 / (1 + x))) 0 :=
      Real.continuous_sqrt.continuousAt.comp hRatio
    have hLinear : ContinuousAt (fun x : ℝ ↦ 1 / Real.sqrt Real.pi - x) 0 :=
      continuousAt_const.sub continuousAt_id
    have hConst : ContinuousAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 := continuousAt_const
    have h0 : lowerFun 0 = ((Real.sqrt 2 * (1 / Real.sqrt Real.pi)) * (1 / 2 : ℝ)) := by
      simp [lowerFun]
    have hContinuous : ContinuousAt lowerFun 0 := (hSqrt.mul hLinear).mul hConst
    simpa only [h0] using hContinuous.tendsto
  exact hLowerFunTendsto.comp asymptoticWindowWidth_tendsto_zero

/-- The upper squeezing constants converge to `1 / √(2π)`. -/
private lemma scaledEvenPoissonUpperApprox_tendsto :
    Tendsto scaledEvenPoissonUpperApprox atTop
      (nhds ((Real.sqrt 2 * (1 / Real.sqrt Real.pi)) * (1 / 2 : ℝ))) := by
  -- Proof comment: the upper-bound formula is continuous at `0`, so the same reciprocal
  -- window-width sequence transports its limit to `1 / √(2π)`.
  let upperFun : ℝ → ℝ := fun x ↦
    Real.sqrt (2 / (1 - x)) * (1 / Real.sqrt Real.pi + x) * (1 / 2 : ℝ)
  have hUpperFunTendsto :
      Tendsto upperFun (nhds 0)
        (nhds ((Real.sqrt 2 * (1 / Real.sqrt Real.pi)) * (1 / 2 : ℝ))) := by
    have hRatio : ContinuousAt (fun x : ℝ ↦ 2 / (1 - x)) 0 := by
      exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hSqrt : ContinuousAt (fun x : ℝ ↦ Real.sqrt (2 / (1 - x))) 0 :=
      Real.continuous_sqrt.continuousAt.comp hRatio
    have hLinear : ContinuousAt (fun x : ℝ ↦ 1 / Real.sqrt Real.pi + x) 0 :=
      continuousAt_const.add continuousAt_id
    have hConst : ContinuousAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 := continuousAt_const
    have h0 : upperFun 0 = ((Real.sqrt 2 * (1 / Real.sqrt Real.pi)) * (1 / 2 : ℝ)) := by
      simp [upperFun]
    have hContinuous : ContinuousAt upperFun 0 := (hSqrt.mul hLinear).mul hConst
    simpa only [h0] using hContinuous.tendsto
  exact hUpperFunTendsto.comp asymptoticWindowWidth_tendsto_zero

/-- Every strict lower target is eventually dominated by the scaled
even-Poisson central-binomial series. -/
private lemma scaledEvenPoissonCentralBinomialSeries_eventuallyGt {a : ℝ}
    (ha : a < ((Real.sqrt 2 * (1 / Real.sqrt Real.pi)) * (1 / 2 : ℝ))) :
    ∀ᶠ μ : ℝ≥0 in atTop, a < scaledEvenPoissonCentralBinomialSeries μ := by
  -- Proof comment: pick one reciprocal window-width for which the lower approximation already
  -- exceeds `a`, and then compare the full series to its central-window contribution.
  by_cases haNeg : a < 0
  · exact Filter.Eventually.of_forall fun μ ↦
      lt_of_lt_of_le haNeg (scaledEvenPoissonCentralBinomialSeries_nonneg μ)
  · rcases
      Filter.eventually_atTop.1 ((tendsto_order.1 scaledEvenPoissonLowerApprox_tendsto).1 a ha)
        with ⟨K, hK⟩
    let δ : ℝ := asymptoticWindowWidth K
    let lowerConst : ℝ := Real.sqrt (2 / (1 + δ)) * (1 / Real.sqrt Real.pi - δ)
    have hδ : 0 < δ := asymptoticWindowWidth_pos K
    have hδ' : δ < 1 := asymptoticWindowWidth_lt_one K
    have haLower : a < lowerConst * (1 / 2 : ℝ) := by
      simpa [δ, lowerConst, scaledEvenPoissonLowerApprox, asymptoticWindowWidth] using hK K le_rfl
    have hWindowTendsto :
        Tendsto (fun μ : ℝ≥0 ↦ lowerConst * evenCentralWindowMass δ μ) atTop
          (nhds (lowerConst * (1 / 2 : ℝ))) := by
      simpa [lowerConst] using
        (poissonEvenCentralWindowMass_tendsto_half δ hδ hδ').const_mul lowerConst
    have hWindowEventually :
        ∀ᶠ μ : ℝ≥0 in atTop, a < lowerConst * evenCentralWindowMass δ μ := by
      exact (tendsto_order.1 hWindowTendsto).1 a haLower
    have hLowerBound :
        ∀ᶠ μ : ℝ≥0 in atTop, lowerConst * evenCentralWindowMass δ μ ≤
          scaledEvenPoissonCentralBinomialSeries μ := by
      filter_upwards [scaledCentralWindowContribution_bounds δ δ hδ hδ' hδ] with μ hCentral
      have hCompNonneg := scaledComplementContribution_nonneg δ μ
      rw [scaledEvenPoissonCentralBinomialSeries_split δ μ]
      linarith [hCentral.1, hCompNonneg]
    exact (hWindowEventually.and hLowerBound).mono fun μ hμ ↦ lt_of_lt_of_le hμ.1 hμ.2

/-- Every strict upper target eventually dominates the scaled
even-Poisson central-binomial series. -/
private lemma scaledEvenPoissonCentralBinomialSeries_eventuallyLt {b : ℝ}
    (hb : ((Real.sqrt 2 * (1 / Real.sqrt Real.pi)) * (1 / 2 : ℝ)) < b) :
    ∀ᶠ μ : ℝ≥0 in atTop, scaledEvenPoissonCentralBinomialSeries μ < b := by
  -- Proof comment: pick one reciprocal window-width for which the upper approximation already
  -- lies below `b`, and then add the explicit complement bound.
  rcases
    Filter.eventually_atTop.1 ((tendsto_order.1 scaledEvenPoissonUpperApprox_tendsto).2 b hb)
      with ⟨K, hK⟩
  let δ : ℝ := asymptoticWindowWidth K
  let upperConst : ℝ := Real.sqrt (2 / (1 - δ)) * (1 / Real.sqrt Real.pi + δ)
  have hδ : 0 < δ := asymptoticWindowWidth_pos K
  have hδ' : δ < 1 := asymptoticWindowWidth_lt_one K
  have hbUpper : upperConst * (1 / 2 : ℝ) < b := by
    simpa [δ, upperConst, scaledEvenPoissonUpperApprox, asymptoticWindowWidth] using hK K le_rfl
  have hUpperTendsto :
      Tendsto
        (fun μ : ℝ≥0 ↦
          upperConst * evenCentralWindowMass δ μ + 1 / (δ ^ (2 : ℕ) * Real.sqrt μ))
        atTop
        (nhds (upperConst * (1 / 2 : ℝ))) := by
    simpa [upperConst] using
      ((poissonEvenCentralWindowMass_tendsto_half δ hδ hδ').const_mul upperConst).add
        (scaledComplementBound_tendsto_zero δ hδ)
  have hUpperEventually :
      ∀ᶠ μ : ℝ≥0 in atTop,
        upperConst * evenCentralWindowMass δ μ + 1 / (δ ^ (2 : ℕ) * Real.sqrt μ) < b := by
    exact (tendsto_order.1 hUpperTendsto).2 b hbUpper
  have hUpperBound :
      ∀ᶠ μ : ℝ≥0 in atTop,
        scaledEvenPoissonCentralBinomialSeries μ ≤
          upperConst * evenCentralWindowMass δ μ + 1 / (δ ^ (2 : ℕ) * Real.sqrt μ) := by
    filter_upwards [scaledCentralWindowContribution_bounds δ δ hδ hδ' hδ,
      scaledComplementContribution_le δ hδ] with μ hCentral hComp
    rw [scaledEvenPoissonCentralBinomialSeries_split δ μ]
    linarith [hCentral.2, hComp]
  exact (hUpperEventually.and hUpperBound).mono fun μ hμ ↦ lt_of_le_of_lt hμ.2 hμ.1

/-- The natural `μ`-scaled even-Poisson central-binomial series
converges to `1 / √(2π)`. -/
private lemma scaledEvenPoissonCentralBinomialSeries_tendsto :
    Tendsto scaledEvenPoissonCentralBinomialSeries
      atTop
      (nhds ((Real.sqrt 2 * (1 / Real.sqrt Real.pi)) * (1 / 2 : ℝ))) := by
  -- Proof comment: the lower and upper eventual estimates are isolated in dedicated helper
  -- lemmas, so `tendsto_order` closes the squeeze without re-elaborating the whole window split.
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact scaledEvenPoissonCentralBinomialSeries_eventuallyGt ha
  · intro b hb
    exact scaledEvenPoissonCentralBinomialSeries_eventuallyLt hb

/-- For two independent Poisson counts each of rate `μ / 2`, their probability of
agreement multiplied by `√μ` tends to `1 / √(2π)` as the total rate `μ` tends to infinity. -/
theorem tendsto_sqrt_mul_poissonDifferenceZeroMass :
    Tendsto (fun μ : ℝ≥0 ↦ Real.sqrt μ * poissonDifferenceZeroMass (μ / 2))
      atTop (nhds (1 / Real.sqrt (2 * Real.pi))) := by
  have hSeries : (fun μ : ℝ≥0 ↦ Real.sqrt μ * poissonDifferenceZeroMass (μ / 2)) =
      scaledEvenPoissonCentralBinomialSeries := by
    funext μ
    rw [poissonDifferenceZeroMass_eq_evenSeries, scaledEvenPoissonCentralBinomialSeries]
    have hRate : 2 * (μ / 2) = μ := mul_div_cancel₀ μ (by norm_num)
    rw [hRate]
  have hConst :
      (Real.sqrt 2 * (1 / Real.sqrt Real.pi)) * (1 / 2 : ℝ) =
        1 / Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [Real.sqrt_ne_zero'.2 Real.pi_pos,
      Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hSeries, ← hConst]
  exact scaledEvenPoissonCentralBinomialSeries_tendsto

end ProbabilityTheory
