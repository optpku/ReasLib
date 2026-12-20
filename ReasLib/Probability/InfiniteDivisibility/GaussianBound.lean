/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.InfiniteDivisibility.CharacteristicFunction
import ReasLib.Analysis.SpecialFunctions.Logarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian lower bounds for characteristic functions

The modulus of the characteristic function of an infinitely divisible real law is
bounded below by `(1 / 2) * exp (-γ * t^2)` for some positive `γ` and all real
`t`. The proof transfers a local modulus bound to exact convolution roots and
extends it to larger frequencies by doubling. The bound rules out
`t ↦ exp (-|t|^α)` as a characteristic function when `α > 2`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 16.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

/-- The characteristic function of each probability law in a sequence
is itself a characteristic function in the CFP sense. -/
private lemma charFunSequence_isCFP
    {ρs : ℕ → ProbabilityMeasure ℝ} (n : ℕ) :
    IsCFP (fun t : ℝ ↦ charFun (ρs n : Measure ℝ) t) := by
  simpa using MeasureTheory.ProbabilityMeasure.isCFP_charFun (ρs n)

/-- Exact convolution roots force a uniform local logarithmic-defect
bound around `0`. -/
private lemma exactRootLocalModulusDefectBound
    {μ : ProbabilityMeasure ℝ} {ρs : ℕ → ProbabilityMeasure ℝ}
    (hpowρ : ∀ᶠ n : ℕ in atTop, ρs n ^ n = μ) :
    ∃ ε > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ s ∈ Set.Icc (-ε) ε, (n : ℝ) * (1 - ‖charFun (ρs n : Measure ℝ) s‖ ^ 2) ≤ C := by
  have hnear :
      {s : ℝ | charFun (μ : Measure ℝ) s ∈ Metric.ball (1 : ℂ) (1 / 2)} ∈ 𝓝 (0 : ℝ) := by
    have hEvent :
        {s : ℝ |
            charFun (μ : Measure ℝ) s ∈
              Metric.ball (charFun (μ : Measure ℝ) 0) (1 / 2)} ∈ 𝓝 (0 : ℝ) := by
      exact
        (MeasureTheory.continuous_charFun (μ := (μ : Measure ℝ))).continuousAt.tendsto.eventually
          (Metric.ball_mem_nhds _ (show 0 < (1 / 2 : ℝ) by norm_num))
    simpa [MeasureTheory.charFun_zero (μ := (μ : Measure ℝ))] using hEvent
  rcases Metric.mem_nhds_iff.mp hnear with ⟨δ, hδpos, hδsubset⟩
  let ε : ℝ := δ / 2
  have hεpos : 0 < ε := by
    dsimp [ε]
    linarith
  have hεlt : ε < δ := by
    dsimp [ε]
    linarith
  have hsmall :
      ∀ s ∈ Set.Icc (-ε) ε, (1 / 2 : ℝ) < ‖charFun (μ : Measure ℝ) s‖ := by
    intro s hs
    have hsabs : |s| ≤ ε := by
      exact abs_le.mpr ⟨hs.1, hs.2⟩
    have hsball : s ∈ Metric.ball (0 : ℝ) δ := by
      change dist s 0 < δ
      simpa [Real.dist_eq] using lt_of_le_of_lt hsabs hεlt
    have hclose : ‖charFun (μ : Measure ℝ) s - 1‖ < (1 / 2 : ℝ) := by
      have hsballφ : charFun (μ : Measure ℝ) s ∈ Metric.ball (1 : ℂ) (1 / 2) := hδsubset hsball
      simpa [Metric.mem_ball, dist_eq_norm] using hsballφ
    have hone_le : (1 : ℝ) ≤ ‖1 - charFun (μ : Measure ℝ) s‖ + ‖charFun (μ : Measure ℝ) s‖ := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        (norm_add_le (1 - charFun (μ : Measure ℝ) s) (charFun (μ : Measure ℝ) s))
    have hclose' : ‖1 - charFun (μ : Measure ℝ) s‖ < (1 / 2 : ℝ) := by
      simpa [norm_sub_rev] using hclose
    nlinarith
  refine ⟨ε, hεpos, -Real.log (1 / 16 : ℝ), ?_, ?_⟩
  · exact neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  · filter_upwards [eventuallyEq_charFun_pow_of_eventually_pow_eq hpowρ] with n hn
    intro s hs
    have hμlower : (1 / 2 : ℝ) < ‖charFun (μ : Measure ℝ) s‖ := hsmall s hs
    have hpowEq := congrFun hn s
    have hpowlower : (1 / 2 : ℝ) < ‖charFun (ρs n : Measure ℝ) s ^ n‖ := by
      simpa [hpowEq] using hμlower
    have hpowSq_ge : (1 / 16 : ℝ) ≤ (‖charFun (ρs n : Measure ℝ) s‖ ^ 2) ^ n := by
      have hsq : (1 / 16 : ℝ) < ‖charFun (ρs n : Measure ℝ) s ^ n‖ ^ 2 := by
        have hhalfSq := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg _)).2 hpowlower
        linarith
      calc
        (1 / 16 : ℝ) ≤ ‖charFun (ρs n : Measure ℝ) s ^ n‖ ^ 2 := le_of_lt hsq
        _ = (‖charFun (ρs n : Measure ℝ) s‖ ^ 2) ^ n := by
            calc
              ‖charFun (ρs n : Measure ℝ) s ^ n‖ ^ 2 =
                  (‖charFun (ρs n : Measure ℝ) s‖ ^ n) ^ 2 := by
                    rw [norm_pow]
              _ = ‖charFun (ρs n : Measure ℝ) s‖ ^ (n * 2) := by
                    rw [pow_mul]
              _ = ‖charFun (ρs n : Measure ℝ) s‖ ^ (2 * n) := by
                    rw [Nat.mul_comm]
              _ = (‖charFun (ρs n : Measure ℝ) s‖ ^ 2) ^ n := by
                    rw [pow_mul]
    -- Proof comment: on the small interval, the exact `n`th-power identity transfers the lower
    -- bound for `charFun μ` into a uniform logarithmic-defect bound for the roots.
    exact Real.nat_mul_one_sub_le_neg_log_of_le_pow
      (by positivity) (by norm_num) hpowSq_ge

/-- A local logarithmic-defect bound for exact roots propagates to a
Gaussian lower bound away from the origin. -/
private theorem charFunLargeFrequencyGaussianLowerBoundOfLocalDefect
    {μ : ProbabilityMeasure ℝ} {ρs : ℕ → ProbabilityMeasure ℝ} {ε C : ℝ}
    (hpowρ : ∀ᶠ n : ℕ in atTop, ρs n ^ n = μ)
    (hεpos : 0 < ε) (hCpos : 0 < C)
    (hlocal : ∀ᶠ n : ℕ in atTop,
      ∀ s ∈ Set.Icc (-ε) ε, (n : ℝ) * (1 - ‖charFun (ρs n : Measure ℝ) s‖ ^ 2) ≤ C) :
    ∃ γ > 0, ∀ t : ℝ, ε ≤ |t| →
      (1 / 2 : ℝ) * Real.exp (-γ * t ^ 2) ≤ ‖charFun (μ : Measure ℝ) t‖ := by
  have hdyadic :
      ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
        ∀ s ∈ Set.Icc (-((2 ^ k : ℝ) * ε)) ((2 ^ k : ℝ) * ε),
          (n : ℝ) * (1 - ‖charFun (ρs n : Measure ℝ) s‖ ^ 2) ≤ (4 ^ k : ℝ) * C := by
    intro k
    induction k with
    | zero =>
        -- Proof comment: the assumed local defect bound is the dyadic base case.
        filter_upwards [hlocal] with n hn s hs
        simpa using hn s (by simpa using hs)
    | succ k ih =>
        filter_upwards [ih] with n hn s hs
        let u : ℝ := s / 2
        have hs_two : 2 * u = s := by
          dsimp [u]
          ring_nf
        have hpow2 : ((2 ^ (k + 1) : ℝ) * ε) = 2 * ((2 ^ k : ℝ) * ε) := by
          simp [pow_succ, mul_left_comm, mul_comm]
        have hu :
            u ∈ Set.Icc (-((2 ^ k : ℝ) * ε)) ((2 ^ k : ℝ) * ε) := by
          rw [hpow2] at hs
          constructor
          · have hsleft := hs.1
            dsimp [u]
            nlinarith
          · have hsright := hs.2
            dsimp [u]
            nlinarith
        have hdbl :
            1 - ‖charFun (ρs n : Measure ℝ) s‖ ^ 2 ≤
              4 * (1 - ‖charFun (ρs n : Measure ℝ) u‖ ^ 2) := by
          simpa only [hs_two] using
            (charFunSequence_isCFP (ρs := ρs) n).one_sub_norm_sq_double_le u
        calc
          (n : ℝ) * (1 - ‖charFun (ρs n : Measure ℝ) s‖ ^ 2)
              ≤ (n : ℝ) * (4 * (1 - ‖charFun (ρs n : Measure ℝ) u‖ ^ 2)) := by
                  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
                  gcongr
          _ = 4 * ((n : ℝ) * (1 - ‖charFun (ρs n : Measure ℝ) u‖ ^ 2)) := by ring
          _ ≤ 4 * ((4 ^ k : ℝ) * C) := by
                have huBound := hn u hu
                nlinarith
          _ = (4 ^ (k + 1) : ℝ) * C := by
                simp [pow_succ, mul_left_comm, mul_comm]
  refine ⟨4 * C / ε ^ 2, by positivity, ?_⟩
  intro t hεle
  have hexists : ∃ m : ℕ, |t| ≤ (2 ^ m : ℝ) * ε := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|t| / ε) (show (1 : ℝ) < 2 by norm_num)
    have hm' : |t| / ε < (2 ^ m : ℝ) := by
      simpa using hm
    have hmul := (div_lt_iff₀ hεpos).mp hm'
    exact ⟨m, le_of_lt (by simpa [mul_comm] using hmul)⟩
  let k : ℕ := Nat.find hexists
  have htk : |t| ≤ (2 ^ k : ℝ) * ε := Nat.find_spec hexists
  have htIcc : t ∈ Set.Icc (-((2 ^ k : ℝ) * ε)) ((2 ^ k : ℝ) * ε) := by
    simpa [abs_le] using htk
  have hbound_t :
      ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (1 - ‖charFun (ρs n : Measure ℝ) t‖ ^ 2) ≤ (4 ^ k : ℝ) * C := by
    filter_upwards [hdyadic k] with n hn
    exact hn t htIcc
  let B : ℝ := (4 ^ k : ℝ) * C
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hmodel :
      Tendsto (fun n : ℕ ↦ (1 - B / n) ^ n) atTop (𝓝 (Real.exp (-B))) := by
    -- Proof comment: compare the dyadic defect bound with the explicit exponential model.
    simpa [B, sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-B)
  have hmodelEventually :
      ∀ᶠ n : ℕ in atTop, Real.exp (-B) / 2 < (1 - B / n) ^ n := by
    have hhalf_lt : Real.exp (-B) / 2 < Real.exp (-B) := by
      have hexp_pos : 0 < Real.exp (-B) := Real.exp_pos (-B)
      nlinarith
    exact hmodel.eventually (Ioi_mem_nhds hhalf_lt)
  have hlarge :
      ∀ᶠ n : ℕ in atTop, B < n := by
    exact tendsto_natCast_atTop_atTop.eventually_gt_atTop B
  have hpowLower :
      ∀ᶠ n : ℕ in atTop,
        Real.exp (-B) / 2 ≤ (‖charFun (ρs n : Measure ℝ) t‖ ^ 2) ^ n := by
    filter_upwards [hbound_t, hmodelEventually, hlarge] with n hn hmodeln hnlarge
    have hn_nat_pos : 0 < n := by
      by_contra hnzero
      have hnzero' : n = 0 := Nat.eq_zero_of_not_pos hnzero
      subst hnzero'
      exact (not_lt.mpr hBnonneg) (by simpa using hnlarge)
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast hn_nat_pos
    have hdefect : 1 - ‖charFun (ρs n : Measure ℝ) t‖ ^ 2 ≤ B / n := by
      rw [le_div_iff₀ hnpos]
      simpa [B, mul_comm, mul_left_comm, mul_assoc] using hn
    have hbase_le : 1 - B / n ≤ ‖charFun (ρs n : Measure ℝ) t‖ ^ 2 := by
      linarith
    have hbase_nonneg : 0 ≤ 1 - B / n := by
      have hdiv_lt : B / n < 1 := by
        rw [div_lt_iff₀ hnpos]
        linarith
      linarith
    have hpow_le :
        (1 - B / n) ^ n ≤ (‖charFun (ρs n : Measure ℝ) t‖ ^ 2) ^ n := by
      exact pow_le_pow_left₀ hbase_nonneg hbase_le n
    exact le_trans (le_of_lt hmodeln) hpow_le
  have hpowEqEventually :
      ∀ᶠ n : ℕ in atTop,
        (‖charFun (ρs n : Measure ℝ) t‖ ^ 2) ^ n = ‖charFun (μ : Measure ℝ) t‖ ^ 2 := by
    filter_upwards [eventuallyEq_charFun_pow_of_eventually_pow_eq hpowρ] with n hn
    have hpowEq := congrFun hn t
    calc
      (‖charFun (ρs n : Measure ℝ) t‖ ^ 2) ^ n
          = ‖charFun (ρs n : Measure ℝ) t ^ n‖ ^ 2 := by
              calc
                (‖charFun (ρs n : Measure ℝ) t‖ ^ 2) ^ n
                    = ‖charFun (ρs n : Measure ℝ) t‖ ^ (2 * n) := by
                        rw [pow_mul]
                _ = ‖charFun (ρs n : Measure ℝ) t‖ ^ (n * 2) := by
                      rw [Nat.mul_comm]
                _ = (‖charFun (ρs n : Measure ℝ) t‖ ^ n) ^ 2 := by
                      rw [pow_mul]
                _ = ‖charFun (ρs n : Measure ℝ) t ^ n‖ ^ 2 := by
                      rw [norm_pow]
      _ = ‖charFun (μ : Measure ℝ) t‖ ^ 2 := by rw [hpowEq]
  have hlimit_lower_sq : Real.exp (-B) / 2 ≤ ‖charFun (μ : Measure ℝ) t‖ ^ 2 := by
    obtain ⟨n, hnLower, hnEq⟩ := (hpowLower.and hpowEqEventually).exists
    exact le_trans hnLower (le_of_eq hnEq)
  have hnorm_le_one :
      ‖charFun (μ : Measure ℝ) t‖ ≤ 1 :=
    MeasureTheory.norm_charFun_le_one (μ := (μ : Measure ℝ)) t
  have hnormSq_le :
      ‖charFun (μ : Measure ℝ) t‖ ^ 2 ≤ ‖charFun (μ : Measure ℝ) t‖ := by
    simpa [pow_two] using
      mul_le_mul_of_nonneg_left hnorm_le_one (norm_nonneg (charFun (μ : Measure ℝ) t))
  have hdyadicLower :
      (1 / 2 : ℝ) * Real.exp (-B) ≤ ‖charFun (μ : Measure ℝ) t‖ := by
    calc
      (1 / 2 : ℝ) * Real.exp (-B) = Real.exp (-B) / 2 := by
        ring
      _ ≤ ‖charFun (μ : Measure ℝ) t‖ ^ 2 := hlimit_lower_sq
      _ ≤ ‖charFun (μ : Measure ℝ) t‖ := hnormSq_le
  have hkBound : (4 ^ k : ℝ) ≤ 4 * t ^ 2 / ε ^ 2 := by
    by_cases hkzero : k = 0
    · have hsq : 1 ≤ t ^ 2 / ε ^ 2 := by
        have hsquare' : ε ^ 2 ≤ |t| ^ 2 := by
          exact (sq_le_sq₀ hεpos.le (abs_nonneg t)).2 hεle
        have hsquare : ε ^ 2 ≤ t ^ 2 := by
          simpa [sq_abs] using hsquare'
        rw [one_le_div₀ (sq_pos_of_pos hεpos)]
        simpa [sq_abs] using hsquare
      rw [hkzero]
      have hmult : t ^ 2 / ε ^ 2 ≤ 4 * t ^ 2 / ε ^ 2 := by
        have hratio_nonneg : 0 ≤ t ^ 2 / ε ^ 2 := by positivity
        calc
          t ^ 2 / ε ^ 2 = 1 * (t ^ 2 / ε ^ 2) := by ring
          _ ≤ 4 * (t ^ 2 / ε ^ 2) := by
                gcongr
                <;> norm_num
          _ = 4 * t ^ 2 / ε ^ 2 := by ring
      exact le_trans hsq hmult
    · have hkpos : 0 < k := Nat.pos_iff_ne_zero.mpr hkzero
      have hprev_not : ¬ |t| ≤ (2 ^ (k - 1) : ℝ) * ε := by
        intro hprev
        have hmin : k ≤ k - 1 := Nat.find_min' hexists hprev
        exact (not_le_of_gt (Nat.sub_lt hkpos (by decide))) hmin
      have hprev_lt : (2 ^ (k - 1) : ℝ) * ε < |t| := by
        exact lt_of_not_ge hprev_not
      have hdiv_lt : (2 ^ (k - 1) : ℝ) < |t| / ε := by
        rw [lt_div_iff₀ hεpos]
        simpa [mul_comm] using hprev_lt
      have hsq_lt : ((2 ^ (k - 1) : ℝ) ^ 2) < (|t| / ε) ^ 2 := by
        gcongr
      have hpow_two : ((2 ^ (k - 1) : ℝ) ^ 2) = (4 ^ (k - 1) : ℝ) := by
        calc
          ((2 ^ (k - 1) : ℝ) ^ 2) = (2 : ℝ) ^ ((k - 1) * 2) := by
            rw [pow_mul]
          _ = (2 : ℝ) ^ (2 * (k - 1)) := by
            rw [Nat.mul_comm]
          _ = ((2 : ℝ) ^ 2) ^ (k - 1) := by
            rw [pow_mul]
          _ = (4 ^ (k - 1) : ℝ) := by
            norm_num
      have hdiv_sq : (|t| / ε) ^ 2 = t ^ 2 / ε ^ 2 := by
        calc
          (|t| / ε) ^ 2 = |t| ^ 2 / ε ^ 2 := by ring
          _ = t ^ 2 / ε ^ 2 := by rw [sq_abs]
      have hpow_lt : (4 ^ (k - 1) : ℝ) < t ^ 2 / ε ^ 2 := by
        simpa [hpow_two, hdiv_sq] using hsq_lt
      have hk_pow : (4 ^ k : ℝ) = (4 ^ (k - 1) : ℝ) * 4 := by
        have hk_nat : (k - 1) + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt hkpos)
        calc
          (4 ^ k : ℝ) = (4 : ℝ) ^ ((k - 1) + 1) := by
            rw [hk_nat]
          _ = (4 ^ (k - 1) : ℝ) * 4 := by
            rw [pow_add, pow_one]
      calc
        (4 ^ k : ℝ) = (4 ^ (k - 1) : ℝ) * 4 := hk_pow
        _ ≤ (t ^ 2 / ε ^ 2) * 4 := by
              exact le_of_lt (by gcongr)
        _ = 4 * t ^ 2 / ε ^ 2 := by ring
  have hgammaBound : ((4 ^ k : ℝ) * C) ≤ (4 * C / ε ^ 2) * t ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hkBound hCpos.le
    calc
      (4 ^ k : ℝ) * C ≤ (4 * t ^ 2 / ε ^ 2) * C := hmul
      _ = (4 * C / ε ^ 2) * t ^ 2 := by
            ring
  have hexpBound :
      (1 / 2 : ℝ) * Real.exp (-(4 * C / ε ^ 2 * t ^ 2)) ≤
        (1 / 2 : ℝ) * Real.exp (-B) := by
    have hexp_le :
        Real.exp (-(4 * C / ε ^ 2 * t ^ 2)) ≤ Real.exp (-B) := by
      apply Real.exp_le_exp.mpr
      linarith [hgammaBound]
    nlinarith
  -- Proof comment: the minimal dyadic scale controls the exponent by a quadratic function of `t`.
  simpa only [neg_mul] using hexpBound.trans hdyadicLower

/-- An infinitely divisible probability law on `ℝ` has a characteristic function with a Gaussian
lower bound. -/
theorem charFun_gaussian_lower_bound_of_isInfinitelyDivisible
    {μ : ProbabilityMeasure ℝ} (hμ : IsInfinitelyDivisible μ) :
    ∃ γ > 0, ∀ t : ℝ, (1 / 2 : ℝ) * Real.exp (-γ * t ^ 2) ≤ ‖charFun (μ : Measure ℝ) t‖ := by
  classical
  let rootLawPNat : ℕ+ → ProbabilityMeasure ℝ := fun n ↦ Classical.choose (hμ.exists_root n)
  have hrootLawPowPNat : ∀ n : ℕ+, rootLawPNat n ^ (n : ℕ) = μ := by
    intro n
    exact Classical.choose_spec (hμ.exists_root n)
  let rootLaw : ℕ → ProbabilityMeasure ℝ := fun n ↦ rootLawPNat (Nat.toPNat' n)
  have hpowρ : ∀ᶠ n : ℕ in atTop, rootLaw n ^ n = μ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    -- Proof comment: after reindexing the positive roots along `Nat.toPNat'`, the exact
    -- convolution-root identity holds for every sufficiently large natural number.
    simpa [rootLaw, PNat.toPNat'_coe hn] using hrootLawPowPNat (Nat.toPNat' n)
  rcases exactRootLocalModulusDefectBound (μ := μ) (ρs := rootLaw) hpowρ with
    ⟨ε₀, hε₀pos, C, hCpos, hlocal₀⟩
  have hnear :
      {s : ℝ | charFun (μ : Measure ℝ) s ∈ Metric.ball (1 : ℂ) (1 / 2)} ∈ 𝓝 (0 : ℝ) := by
    -- Proof comment: continuity of `charFun μ` at the origin gives a neighborhood where the
    -- characteristic function stays within distance `1/2` of `1`.
    have hEvent :
        {s : ℝ |
            charFun (μ : Measure ℝ) s ∈
              Metric.ball (charFun (μ : Measure ℝ) 0) (1 / 2)} ∈ 𝓝 (0 : ℝ) := by
      exact
        (MeasureTheory.continuous_charFun (μ := (μ : Measure ℝ))).continuousAt.tendsto.eventually
          (Metric.ball_mem_nhds _ (show 0 < (1 / 2 : ℝ) by norm_num))
    simpa [MeasureTheory.charFun_zero (μ := (μ : Measure ℝ))] using hEvent
  rcases Metric.mem_nhds_iff.mp hnear with ⟨δ, hδpos, hδsubset⟩
  let ε : ℝ := min ε₀ (δ / 2)
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  have hεδ : ε < δ := by
    have hδhalf : δ / 2 < δ := by
      linarith
    exact lt_of_le_of_lt (min_le_right _ _) hδhalf
  have hlocal :
      ∀ᶠ n : ℕ in atTop,
        ∀ s ∈ Set.Icc (-ε) ε, (n : ℝ) * (1 - ‖charFun (rootLaw n : Measure ℝ) s‖ ^ 2) ≤ C := by
    filter_upwards [hlocal₀] with n hn s hs
    have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
    apply hn s
    constructor
    · nlinarith [hs.1, hε_le_ε₀]
    · nlinarith [hs.2, hε_le_ε₀]
  rcases charFunLargeFrequencyGaussianLowerBoundOfLocalDefect
      (μ := μ) (ρs := rootLaw) (ε := ε) (C := C) hpowρ hεpos hCpos hlocal with
    ⟨γ, hγpos, hlarge⟩
  have hsmall :
      ∀ t : ℝ, |t| < ε → (1 / 2 : ℝ) < ‖charFun (μ : Measure ℝ) t‖ := by
    intro t ht
    have htball : t ∈ Metric.ball (0 : ℝ) δ := by
      change dist t 0 < δ
      simpa [Real.dist_eq] using lt_of_lt_of_le ht hεδ.le
    have hclose : ‖charFun (μ : Measure ℝ) t - 1‖ < (1 / 2 : ℝ) := by
      have htballφ : charFun (μ : Measure ℝ) t ∈ Metric.ball (1 : ℂ) (1 / 2) := hδsubset htball
      simpa [Metric.mem_ball, dist_eq_norm] using htballφ
    have hone_le : (1 : ℝ) ≤ ‖1 - charFun (μ : Measure ℝ) t‖ + ‖charFun (μ : Measure ℝ) t‖ := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        (norm_add_le (1 - charFun (μ : Measure ℝ) t) (charFun (μ : Measure ℝ) t))
    have hclose' : ‖1 - charFun (μ : Measure ℝ) t‖ < (1 / 2 : ℝ) := by
      simpa [norm_sub_rev] using hclose
    nlinarith
  refine ⟨γ, hγpos, ?_⟩
  intro t
  by_cases hεle : ε ≤ |t|
  · exact hlarge t hεle
  · have habs_lt : |t| < ε := lt_of_not_ge hεle
    have hsmall_t : (1 / 2 : ℝ) < ‖charFun (μ : Measure ℝ) t‖ := hsmall t habs_lt
    have hleft_le :
        (1 / 2 : ℝ) * Real.exp (-γ * t ^ 2) ≤ 1 / 2 := by
      have hexp_le_one : Real.exp (-γ * t ^ 2) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        nlinarith [sq_nonneg t, hγpos]
      nlinarith
    -- Proof comment: once `t` stays in the small continuity neighborhood, the norm is already
    -- strictly above `1/2`, so the Gaussian lower bound is automatic.
    exact le_trans hleft_le (le_of_lt hsmall_t)

end MeasureTheory.ProbabilityMeasure

/-- Every infinitely divisible characteristic function on `ℝ` admits a Gaussian
lower bound; there is `γ > 0` such that `|φ(t)| ≥ (1 / 2) e^{-γ t^2}` for all real `t`. -/
-- Proof sketch: realize `φ` as the characteristic function of an infinitely divisible
-- probability law, then apply the Gaussian lower bound for that law.
theorem IsInfinitelyDivisibleCFP.gaussian_lower_bound
    {φ : ℝ → ℂ} (hφ : IsInfinitelyDivisibleCFP φ) :
    ∃ γ > 0, ∀ t : ℝ, (1 / 2 : ℝ) * Real.exp (-γ * t ^ 2) ≤ ‖φ t‖ := by
  rcases hφ.exists_probabilityMeasure with ⟨μ, hμchar, hμinf⟩
  rcases
      MeasureTheory.ProbabilityMeasure.charFun_gaussian_lower_bound_of_isInfinitelyDivisible hμinf
      with ⟨γ, hγpos, hbound⟩
  refine ⟨γ, hγpos, ?_⟩
  intro t
  -- Proof comment: rewrite the characteristic function using its representing law.
  simpa [hμchar] using hbound t

/-- If the stretched exponential is a CFP, then scaling its witness
produces all positive integer roots, so it is infinitely divisible in the CFP sense. -/
private theorem stretchedExponentialIsInfinitelyDivisibleCFPOfIsCFP
    {α : ℝ} (hα : 0 < α) :
    IsCFP (fun t : ℝ ↦ Complex.exp (-(|t| ^ α : ℝ))) →
      IsInfinitelyDivisibleCFP (fun t : ℝ ↦ Complex.exp (-(|t| ^ α : ℝ))) := by
  intro hcfp
  rcases hcfp with ⟨μ, hμchar⟩
  intro n
  let c : ℝ := (n : ℝ) ^ (-1 / α)
  let ν : ProbabilityMeasure ℝ :=
    μ.map (fun x : ℝ ↦ c * x)
  refine ⟨fun t : ℝ ↦ Complex.exp (-(|t| ^ α / (n : ℝ) : ℝ)), ?_, ?_⟩
  · refine ⟨ν, ?_⟩
    funext t
    have hn_pos : 0 < (n : ℝ) := by
      exact_mod_cast n.pos
    have hc_pos : 0 < c := by
      dsimp [c]
      exact Real.rpow_pos_of_pos hn_pos _
    have hscale :
        |c * t| ^ α = |t| ^ α / (n : ℝ) := by
      calc
        |c * t| ^ α = (c * |t|) ^ α := by
          rw [abs_mul, abs_of_nonneg hc_pos.le]
        _ = c ^ α * |t| ^ α := by
          rw [Real.mul_rpow hc_pos.le (abs_nonneg t)]
        _ = ((n : ℝ) ^ (-1 / α)) ^ α * |t| ^ α := by
          rfl
        _ = (n : ℝ) ^ (-1 : ℝ) * |t| ^ α := by
          have hmul : (-1 / α) * α = (-1 : ℝ) := by
            field_simp [hα.ne']
          rw [← Real.rpow_mul hn_pos.le, hmul]
        _ = (n : ℝ)⁻¹ * |t| ^ α := by
          rw [Real.rpow_neg_one]
        _ = |t| ^ α / (n : ℝ) := by
          ring
    -- Proof comment: scaling the underlying law by `c = n^(-1 / α)` divides the exponent by `n`.
    calc
      charFun (ν : Measure ℝ) t = charFun (μ : Measure ℝ) (c * t) := by
        simpa only [ν, ProbabilityMeasure.toMeasure_map] using (MeasureTheory.charFun_map_mul (μ := (μ : Measure ℝ)) c t)
      _ = Complex.exp (-(|c * t| ^ α : ℝ)) := by
            rw [hμchar]
      _ = Complex.exp (-(|t| ^ α / (n : ℝ) : ℝ)) := by
            rw [hscale]
  · funext t
    symm
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast n.ne_zero
    have hmulReal : (n : ℝ) * (-(|t| ^ α / (n : ℝ) : ℝ)) = -( |t| ^ α : ℝ) := by
      field_simp [hn0]
    -- Proof comment: the explicit root exponent multiplies back to the original stretched
    -- exponent after taking the `n`th power.
    calc
      Complex.exp (-(|t| ^ α / (n : ℝ) : ℝ)) ^ (n : ℕ)
          = Complex.exp ((n : ℂ) * (-(|t| ^ α / (n : ℝ) : ℝ))) := by
              rw [← Complex.exp_nat_mul]
      _ = Complex.exp (-(|t| ^ α : ℝ)) := by
            congr 1
            exact_mod_cast hmulReal

/-- For `α > 2`, the stretched exponential eventually lies below any
Gaussian lower bound. -/
private theorem existsStretchedExponentialBelowGaussian
    {α γ : ℝ} (hα : 2 < α) (hγ : 0 < γ) :
    ∃ t > 0, Real.exp (-(t ^ α : ℝ)) < (1 / 2 : ℝ) * Real.exp (-γ * t ^ 2) := by
  have hα' : 0 < α - 2 := by
    linarith
  have hγnonneg : 0 ≤ γ := hγ.le
  have hlarge :
      ∀ᶠ t : ℝ in atTop, γ + Real.log 2 < t ^ (α - 2) := by
    exact (_root_.tendsto_rpow_atTop hα').eventually_gt_atTop (γ + Real.log 2)
  have hgtOne : ∀ᶠ t : ℝ in atTop, 1 < t := eventually_gt_atTop 1
  rcases (hgtOne.and hlarge).exists with ⟨t, htgtOne, hdom⟩
  have htpos : 0 < t := lt_trans zero_lt_one htgtOne
  have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have htSqGe : 1 ≤ t ^ 2 := by
    nlinarith
  have hsplit : t ^ α = t ^ (α - 2) * t ^ 2 := by
    calc
      t ^ α = t ^ ((α - 2) + 2) := by
        congr 1
        linarith
      _ = t ^ (α - 2) * t ^ 2 := by
            simpa using (Real.rpow_add htpos (α - 2) (2 : ℝ))
  have hlin :
      γ * t ^ 2 + Real.log 2 < t ^ α := by
    have hmul : (γ + Real.log 2) * t ^ 2 < t ^ α := by
      have htmp := mul_lt_mul_of_pos_right hdom (show 0 < t ^ 2 by positivity)
      calc
        (γ + Real.log 2) * t ^ 2 < t ^ (α - 2) * t ^ 2 := htmp
        _ = t ^ α := hsplit.symm
    have hleft :
        γ * t ^ 2 + Real.log 2 ≤ (γ + Real.log 2) * t ^ 2 := by
      nlinarith [hγnonneg, hlog_nonneg, htSqGe]
    exact lt_of_le_of_lt hleft hmul
  have hhalfExp : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨t, htpos, ?_⟩
  -- Proof comment: once `t^(α-2)` dominates `γ + log 2`, exponentiating the rearranged
  -- inequality gives the desired strict comparison.
  calc
    Real.exp (-(t ^ α : ℝ)) < Real.exp (-(γ * t ^ 2 + Real.log 2)) := by
      apply Real.exp_lt_exp.mpr
      linarith
    _ = Real.exp (-γ * t ^ 2) * Real.exp (-Real.log 2) := by
          have hsplitExp : -(γ * t ^ 2 + Real.log 2) = -γ * t ^ 2 + -Real.log 2 := by
            ring_nf
          rw [hsplitExp, Real.exp_add]
    _ = (1 / 2 : ℝ) * Real.exp (-γ * t ^ 2) := by
          rw [hhalfExp]
          ring_nf

/-- For `α > 2`, the stretched exponential `t ↦ exp (-|t|^α)` is not a characteristic function
on `ℝ`. -/
-- Proof sketch: if the stretched exponential were a CFP, the scaling identity
-- `exp (-|t|^α) = (exp (-|t|^α / n))^n` would make it infinitely divisible. The Gaussian lower
-- bound would then contradict the strictly faster decay when `α > 2`.
theorem not_isCFP_exp_neg_abs_rpow
    {α : ℝ} (hα : 2 < α) :
    ¬ IsCFP (fun t : ℝ ↦ Complex.exp (-(|t| ^ α : ℝ))) := by
  intro hcfp
  have hInfDiv :
      IsInfinitelyDivisibleCFP (fun t : ℝ ↦ Complex.exp (-(|t| ^ α : ℝ))) :=
    stretchedExponentialIsInfinitelyDivisibleCFPOfIsCFP (show 0 < α by linarith) hcfp
  rcases hInfDiv.gaussian_lower_bound with ⟨γ, hγpos, hbound⟩
  rcases existsStretchedExponentialBelowGaussian hα hγpos with ⟨t, htpos, hlt⟩
  have hgauss := hbound t
  have hnorm_exp : ‖Complex.exp (-(t ^ α : ℝ))‖ = Real.exp (-(t ^ α : ℝ)) := by
    simpa using Complex.norm_exp_ofReal (-(t ^ α : ℝ))
  -- Proof comment: at the chosen large positive frequency, the Gaussian lower bound is strictly
  -- larger than the stretched exponential, contradicting the norm identity for `Complex.exp`.
  exact (not_le_of_gt hlt) (by
    simpa [abs_of_pos htpos, hnorm_exp] using hgauss)
