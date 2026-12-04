/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import ReasLib.Probability.Distributions.RademacherSum
public import ReasLib.Probability.LargeDeviations.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper-tail large deviations for Rademacher sums

For a sum `Sₙ` of `n` independent symmetric signs and a threshold `x ≥ 0`,
the normalized logarithm of the probability of `Sₙ ≥ n * x` converges to
the negative Cramér rate. The rate equals the binary-entropy expression
on `[-1, 1]` and is infinite outside it. The proof estimates the binomial
tail by its leading term and uses Stirling's formula.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The Rademacher Cramér rate function: it is the Bernoulli Cramér rate on
`[-1, 1]` and `∞` outside that interval. -/
@[expose]
def rademacherCramerRateFunction (x : ℝ) : EReal :=
  if |x| ≤ 1 then (bernoulliCramerRateFunction x : EReal) else ⊤

/-- On `[-1, 1]`, the Rademacher Cramér rate function agrees with the Bernoulli Cramér rate. -/
theorem rademacherCramerRateFunction_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    rademacherCramerRateFunction x = bernoulliCramerRateFunction x := by
  simp [rademacherCramerRateFunction, hx]

-- Proof sketch: combine `rademacherCramerRateFunction_of_abs_le_one` with the defining equation of
-- `bernoulliCramerRateFunction` and rewrite the division by `2` into the textbook entropy
-- expression on `[-1,1]`.
/-- On `[-1, 1]`, the Rademacher Cramér rate is the sum of the logarithms of `1 + x` and
`1 - x`, weighted by `(1 + x) / 2` and `(1 - x) / 2` respectively. -/
theorem rademacher_largeDeviationRate_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    rademacherCramerRateFunction x =
      ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) := by
  -- Proof comment: first replace the `EReal`-valued rate by the Bernoulli branch, then rewrite
  -- the factor `1 / 2` into the textbook affine weights.
  rw [rademacherCramerRateFunction_of_abs_le_one hx, bernoulliCramerRateFunction]
  have hReal :
      ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / 2 =
        ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) := by
    ring
  change
    ((((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / 2 : ℝ) : EReal) =
      ((((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) : ℝ) : EReal)
  exact_mod_cast hReal

/-- Every coordinate of an i.i.d. real Rademacher family lies in `{-1, 1}` almost surely. -/
private theorem rademacherCoordinate_ae_eq_pm_one
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) rademacherRealMeasure P)
    (n : ℕ) :
    ∀ᵐ ω ∂P, X n ω = -1 ∨ X n ω = 1 := by
  -- Identical distribution transports the law of `X 0` to the `n`-th coordinate.
  have hLaw := (hX_iid.identDistrib 0 n).hasLaw hX0_law
  have hMeasurable : Measurable (fun z : ℝ ↦ z = -1 ∨ z = 1) :=
    (measurableSet_singleton (-1 : ℝ) |>.union (measurableSet_singleton (1 : ℝ))).mem
  refine (hLaw.ae_iff hMeasurable).2 ?_
  rw [rademacherRealMeasure_eq]
  simp

/-- Once `k` is on the upper half of the Pascal row, the next binomial
coefficient is no larger. -/
private theorem chooseSucc_le_of_half_le {n k : ℕ} (hhalf : n ≤ 2 * k) :
    Nat.choose n (k + 1) ≤ Nat.choose n k := by
  -- Proof comment: reflect the row around its midpoint and apply the standard monotonicity of
  -- `Nat.choose` on the increasing half.
  by_cases hkn : n < k + 1
  · rw [Nat.choose_eq_zero_of_lt hkn]
    exact Nat.zero_le _
  · have hk1 : k + 1 ≤ n := Nat.not_lt.mp hkn
    have hk : k ≤ n := Nat.le_trans (Nat.le_succ k) hk1
    have hleft : n - (k + 1) < n / 2 := by
      omega
    have hmono :
        Nat.choose n (n - (k + 1)) ≤ Nat.choose n (n - (k + 1) + 1) := by
      exact Nat.choose_le_succ_of_lt_half_left hleft
    have hstep : Nat.choose n (n - (k + 1)) ≤ Nat.choose n (n - k) := by
      simpa [show n - (k + 1) + 1 = n - k by omega] using hmono
    rw [Nat.choose_symm hk1, Nat.choose_symm hk] at hstep
    exact hstep

/-- The affine threshold index `ceil(n (1 + x) / 2)` lies on or beyond
the midpoint when `x ≥ 0`. -/
private theorem prefixLength_le_two_mul_upperTailIndex {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    n ≤ 2 * Nat.ceil (((n : ℝ) * (1 + x)) / 2) := by
  -- Proof comment: compare `n / 2` with the affine threshold in `ℝ`, then pass to the integer
  -- ceiling.
  have hCeil :
      (((n : ℝ) * (1 + x)) / 2 : ℝ) ≤ Nat.ceil (((n : ℝ) * (1 + x)) / 2) := by
    exact_mod_cast (Nat.le_ceil (((n : ℝ) * (1 + x)) / 2))
  have hReal : (n : ℝ) ≤ 2 * Nat.ceil (((n : ℝ) * (1 + x)) / 2) := by
    have hBase : (n : ℝ) ≤ 2 * ((((n : ℝ) * (1 + x)) / 2 : ℝ)) := by
      nlinarith
    nlinarith
  exact_mod_cast hReal

/-- Once the starting index is on the upper half of the Pascal row, every
later binomial coefficient is bounded by the first one. -/
private theorem choose_le_choose_of_upperHalf {n a k : ℕ}
    (hhalf : n ≤ 2 * a) (hak : a ≤ k) :
    Nat.choose n k ≤ Nat.choose n a := by
  -- Proof comment: iterate the one-step upper-half monotonicity from `a` up to `k`.
  let d := k - a
  have hd :
      Nat.choose n (a + d) ≤ Nat.choose n a := by
    induction d with
    | zero =>
        simp
    | succ d ih =>
        have hstep :
            Nat.choose n (a + d + 1) ≤ Nat.choose n (a + d) := by
          refine chooseSucc_le_of_half_le ?_
          omega
        exact hstep.trans ih
  simpa [d, Nat.add_sub_of_le hak] using hd

/-- The upper binomial tail is squeezed between its first term and
`(n + 1)` times that first term. -/
private theorem binomialTailFirstTerm_bounds {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (Nat.choose n (Nat.ceil (((n : ℝ) * (1 + x)) / 2)) : ENNReal) ≤
        Finset.sum (Finset.Icc (Nat.ceil (((n : ℝ) * (1 + x)) / 2)) n)
          (fun k ↦ (Nat.choose n k : ENNReal)) ∧
      Finset.sum (Finset.Icc (Nat.ceil (((n : ℝ) * (1 + x)) / 2)) n)
          (fun k ↦ (Nat.choose n k : ENNReal)) ≤
        (n + 1 : ENNReal) * (Nat.choose n (Nat.ceil (((n : ℝ) * (1 + x)) / 2)) : ENNReal) := by
  -- Proof comment: the upper-half monotonicity of the Pascal row reduces the whole tail to its
  -- first term up to the interval cardinality.
  let a : ℕ := Nat.ceil (((n : ℝ) * (1 + x)) / 2)
  have hhalf : n ≤ 2 * a := prefixLength_le_two_mul_upperTailIndex hx n
  constructor
  · by_cases ha : a ≤ n
    · have ha_mem : a ∈ Finset.Icc a n := Finset.mem_Icc.mpr ⟨le_rfl, ha⟩
      have hsingle :
          (Nat.choose n a : ENNReal) ≤
            Finset.sum (Finset.Icc a n) (fun k ↦ (Nat.choose n k : ENNReal)) := by
        exact Finset.single_le_sum
          (s := Finset.Icc a n)
          (a := a)
          (f := fun k ↦ (Nat.choose n k : ENNReal))
          (fun k hk ↦ by positivity)
          ha_mem
      simpa [a] using hsingle
    · have hchoose_zero : Nat.choose n a = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ha)
      have hIcc_empty : Finset.Icc a n = ∅ := Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge ha)
      have hsum_zero :
          Finset.sum (Finset.Icc a n) (fun k ↦ (Nat.choose n k : ENNReal)) = 0 := by
        simp [hIcc_empty]
      simp [a, hchoose_zero, hsum_zero]
  · have hsumBound :
        Finset.sum (Finset.Icc a n) (fun k ↦ (Nat.choose n k : ENNReal)) ≤
          (n + 1 : ENNReal) * (Nat.choose n a : ENNReal) := by
      calc
        Finset.sum (Finset.Icc a n) (fun k ↦ (Nat.choose n k : ENNReal))
            ≤ Finset.sum (Finset.Icc a n) (fun _ ↦ (Nat.choose n a : ENNReal)) := by
                refine Finset.sum_le_sum ?_
                intro k hk
                exact_mod_cast
                  choose_le_choose_of_upperHalf (n := n) (a := a) (k := k) hhalf
                    (Finset.mem_Icc.mp hk).1
        _ = ((Finset.Icc a n).card : ENNReal) * (Nat.choose n a : ENNReal) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n + 1 : ENNReal) * (Nat.choose n a : ENNReal) := by
              refine mul_le_mul_left ?_ (Nat.choose n a : ENNReal)
              exact_mod_cast (show (Finset.Icc a n).card ≤ n + 1 by
                rw [Nat.card_Icc]
                omega)
    simpa [a] using hsumBound

/-- Every partial sum is pathwise bounded above by its length because
each summand is almost surely either `-1` or `1`. -/
private theorem partialSum_le_prefixLength_ae
    (hSigns : ∀ n : ℕ, ∀ᵐ ω ∂P, X n ω = -1 ∨ X n ω = 1) :
    ∀ n : ℕ, ∀ᵐ ω ∂P, partialSum X n ω ≤ n := by
  -- Proof comment: this is the pathwise induction `S_{n+1} = S_n + X_n` with the increment bound
  -- `X_n ≤ 1`.
  intro n
  induction n with
  | zero =>
      exact Filter.Eventually.of_forall fun ω ↦ by simp [partialSum_apply]
  | succ n ih =>
      filter_upwards [ih, hSigns n] with ω hprefix hsign
      have hstep : X n ω ≤ 1 := by
        rcases hsign with hneg | hpos
        · linarith
        · linarith
      rw [partialSum_apply] at hprefix
      rw [partialSum_apply]
      rw [Finset.sum_range_succ]
      have hbound : (∑ i ∈ Finset.range n, X i ω) + X n ω ≤ (n : ℝ) + 1 := by
        linarith
      simpa [Nat.cast_add] using hbound

/-- If `x ≤ 1`, then the affine ceiling index for the upper tail never
exceeds the prefix length. -/
private theorem upperTailIndex_le_self {x : ℝ} (hx : x ≤ 1) (n : ℕ) :
    Nat.ceil (((n : ℝ) * (1 + x)) / 2) ≤ n := by
  -- Proof comment: compare the affine threshold with `n` already in `ℝ`, and then pass to the
  -- natural ceiling.
  refine Nat.ceil_le.2 ?_
  have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  nlinarith

/-- In the strict interior regime `0 ≤ x < 1`, the affine ceiling index
is eventually strictly between `0` and `n`. -/
private theorem upperTailIndex_eventually_strictInterior {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∀ᶠ n : ℕ in atTop,
      0 < Nat.ceil (((n : ℝ) * (1 + x)) / 2) ∧
        Nat.ceil (((n : ℝ) * (1 + x)) / 2) < n := by
  -- Proof comment: the threshold eventually sits strictly inside `(0, n)` because `(1 + x) / 2`
  -- lies strictly between `0` and `1`.
  let N : ℕ := Nat.ceil (2 / (1 - x))
  have hN_pos : 0 < N := by
    refine Nat.ceil_pos.2 ?_
    have hx_pos : 0 < 1 - x := sub_pos.mpr hx1
    positivity
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hn
  constructor
  · have hExpr_pos : 0 < (((n : ℝ) * (1 + x)) / 2) := by
      have hn_real : 0 < (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
    exact Nat.ceil_pos.mpr hExpr_pos
  · have hN_le : (2 / (1 - x) : ℝ) ≤ n := by
      have hceil_le : (Nat.ceil (2 / (1 - x)) : ℝ) ≤ n := by
        exact_mod_cast hn
      have hbase : (2 / (1 - x) : ℝ) ≤ Nat.ceil (2 / (1 - x)) := by
        exact_mod_cast Nat.le_ceil (2 / (1 - x))
      exact hbase.trans hceil_le
    have hx_gap : 0 < 1 - x := sub_pos.mpr hx1
    have hGap' : 2 ≤ (n : ℝ) * (1 - x) := by
      exact (div_le_iff₀ hx_gap).mp (by simpa [mul_comm] using hN_le)
    have hGap : 1 ≤ (n : ℝ) * (1 - x) / 2 := by
      nlinarith
    have hCeilLt :
        (Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) <
          (((n : ℝ) * (1 + x)) / 2) + 1 := by
      refine Nat.ceil_lt_add_one ?_
      positivity
    have hUpper :
        (((n : ℝ) * (1 + x)) / 2) + 1 ≤ n := by
      nlinarith
    have hlt_real : (Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) < n :=
      lt_of_lt_of_le hCeilLt hUpper
    exact_mod_cast hlt_real

/-- The normalized affine ceiling index converges to the magnetization
parameter `x`. -/
private theorem upperTailIndexMagnetization_tendsto {x : ℝ} (hx0 : 0 ≤ x) :
    Tendsto
      (fun n : ℕ ↦ ((2 * Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n - 1))
      atTop
      (𝓝 x) := by
  -- Proof comment: this is the affine rewrite of the standard ceiling asymptotic for
  -- `((1 + x) / 2) n`.
  have hHalf : 0 ≤ (1 + x) / 2 := by
    nlinarith
  have hCeil :
      Tendsto
        (fun n : ℕ ↦ ((Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n))
        atTop
        (𝓝 ((1 + x) / 2)) := by
    -- Proof comment: rewrite the threshold as the ceiling of `((1 + x) / 2) * n` and apply the
    -- standard ceiling-over-`n` limit.
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using
      (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (a := (1 + x) / 2) hHalf).comp
        tendsto_natCast_atTop_atTop
  -- Proof comment: the magnetization expression is the affine image `u ↦ 2u - 1` of the
  -- normalized threshold index.
  have hAffineRaw :
      Tendsto
        (fun n : ℕ ↦ (2 : ℝ) * (((Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n)) - 1)
        atTop
        (𝓝 ((2 : ℝ) * ((1 + x) / 2) - 1)) :=
    (tendsto_const_nhds.mul hCeil).sub tendsto_const_nhds
  have hAffine :
      Tendsto
        (fun n : ℕ ↦ (2 : ℝ) * (((Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n)) - 1)
        atTop
        (𝓝 x) := by
    convert hAffineRaw using 2
    ring
  have hRewrite :
      (fun n : ℕ ↦ ((2 * Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n - 1)) =
        (fun n : ℕ ↦ (2 : ℝ) * (((Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n)) - 1) := by
    funext n
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  simpa [hRewrite] using hAffine

/-- The affine ceiling index and its complement both have the expected
strict-interior proportions. -/
private theorem upperTailIndexHalves_tendsto {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto
        (fun n : ℕ ↦ ((Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n))
        atTop
        (𝓝 ((1 + x) / 2)) ∧
      Tendsto
        (fun n : ℕ ↦ ((n - Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n))
        atTop
        (𝓝 ((1 - x) / 2)) := by
  have hHalfNonneg : 0 ≤ (1 + x) / 2 := by
    nlinarith
  have hFirst :
      Tendsto
        (fun n : ℕ ↦ ((Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n))
        atTop
        (𝓝 ((1 + x) / 2)) := by
    -- Proof comment: rewrite the threshold as the ceiling of `((1 + x) / 2) * n` and apply the
    -- standard ceiling-over-`n` limit.
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using
      (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (a := (1 + x) / 2) hHalfNonneg).comp
        tendsto_natCast_atTop_atTop
  have hRewrite :
      (fun n : ℕ ↦ ((n - Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n)) =ᶠ[atTop]
        fun n : ℕ ↦ 1 - ((Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n) := by
    -- Proof comment: once `n ≥ 1`, the complement ratio is the affine transform `u ↦ 1 - u` of
    -- the threshold ratio.
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hle : Nat.ceil (((n : ℝ) * (1 + x)) / 2) ≤ n := upperTailIndex_le_self (le_of_lt hx1) n
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.succ_le_iff.mp hn)
    rw [sub_div]
    field_simp [hn0]
  have hSecondRaw :
      Tendsto
        (fun n : ℕ ↦ 1 - ((Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n))
        atTop
        (𝓝 (1 - (1 + x) / 2)) :=
    tendsto_const_nhds.sub hFirst
  have hSecond :
      Tendsto
        (fun n : ℕ ↦ ((n - Nat.ceil (((n : ℝ) * (1 + x)) / 2) : ℝ) / n))
        atTop
        (𝓝 ((1 - x) / 2)) := by
    -- Proof comment: the complement proportion is the affine image of the first ratio.
    convert hSecondRaw.congr' hRewrite.symm using 1
    ring
  exact ⟨hFirst, hSecond⟩

/-- The first term of the strict-interior binomial tail has the entropy
asymptotic from Stirling's formula. -/
private theorem upperTailLogChoose_tendstoEntropy {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto
      (fun n : ℕ ↦ Real.log (Nat.choose n (Nat.ceil (((n : ℝ) * (1 + x)) / 2))) / n)
      atTop
      (𝓝 (Real.log 2 - bernoulliCramerRateFunction x)) := by
  let a : ℕ → ℕ := fun n ↦ Nat.ceil (((n : ℝ) * (1 + x)) / 2)
  let b : ℕ → ℕ := fun n ↦ n - a n
  obtain ⟨ha, hb⟩ := upperTailIndexHalves_tendsto hx0 hx1
  have hp : 0 < (1 + x) / 2 := by
    nlinarith
  have hq : 0 < (1 - x) / 2 := by
    nlinarith
  have hnRatio :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) / n)) atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.succ_le_iff.mp hn)
    field_simp [hn0]
  have hFactorialN :
      Tendsto
        (fun n : ℕ ↦ (Real.log (Nat.factorial n) - ((n : ℝ) * Real.log n - (n : ℝ))) / n)
        atTop
        (𝓝 (0 : ℝ)) := by
    simpa using Stirling.tendsto_log_factorial_sub_scale_div (m := fun n ↦ n) hnRatio zero_lt_one
  have hFactorialA :
      Tendsto
        (fun n : ℕ ↦ (Real.log (Nat.factorial (a n)) - ((a n : ℝ) * Real.log n - (a n : ℝ))) / n)
        atTop
        (𝓝 (((1 + x) / 2) * Real.log ((1 + x) / 2))) := by
    exact Stirling.tendsto_log_factorial_sub_scale_div (m := a) ha hp
  have hFactorialB :
      Tendsto
        (fun n : ℕ ↦ (Real.log (Nat.factorial (b n)) - ((b n : ℝ) * Real.log n - (b n : ℝ))) / n)
        atTop
        (𝓝 (((1 - x) / 2) * Real.log ((1 - x) / 2))) := by
    have hb' : Tendsto (fun n : ℕ ↦ ((b n : ℝ) / n)) atTop (𝓝 ((1 - x) / 2)) := by
      refine hb.congr' ?_
      filter_upwards with n
      have haLe : a n ≤ n := upperTailIndex_le_self (le_of_lt hx1) n
      simp [b, a, Nat.cast_sub haLe]
    simpa using Stirling.tendsto_log_factorial_sub_scale_div (m := b) hb' hq
  have hRewrite :
      (fun n : ℕ ↦ Real.log (Nat.choose n (a n)) / n) =ᶠ[atTop]
        fun n : ℕ ↦
          ((Real.log (Nat.factorial n) - ((n : ℝ) * Real.log n - (n : ℝ))) / n) -
            ((Real.log (Nat.factorial (a n)) - ((a n : ℝ) * Real.log n - (a n : ℝ))) / n) -
              ((Real.log (Nat.factorial (b n)) - ((b n : ℝ) * Real.log n - (b n : ℝ))) / n) := by
    filter_upwards [upperTailIndex_eventually_strictInterior hx0 hx1] with n hn
    have haLe : a n ≤ n := Nat.le_of_lt hn.2
    have hbEq : a n + b n = n := by
      simp [b, a, Nat.add_sub_of_le haLe]
    have hChoose :
        Nat.choose n (a n) * (a n).factorial * (b n).factorial = n.factorial := by
      simpa [b, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        (Nat.choose_mul_factorial_mul_factorial haLe)
    have hChooseReal :
        (Nat.choose n (a n) : ℝ) * (((a n).factorial : ℝ) * ((b n).factorial : ℝ)) =
          (n.factorial : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using hChoose)
    have hChoosePos : 0 < Nat.choose n (a n) := Nat.choose_pos haLe
    have hLogFactors :
        Real.log (((a n).factorial : ℝ) * ((b n).factorial : ℝ)) =
          Real.log ((a n).factorial : ℝ) + Real.log ((b n).factorial : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity)]
    have hLogChoose :
        Real.log (Nat.choose n (a n)) =
          Real.log (n.factorial : ℝ) -
            Real.log ((a n).factorial : ℝ) - Real.log ((b n).factorial : ℝ) := by
      have hLogProd :
          Real.log (n.factorial : ℝ) =
            Real.log (Nat.choose n (a n) : ℝ) +
              Real.log (((a n).factorial : ℝ) * ((b n).factorial : ℝ)) := by
        rw [← hChooseReal, Real.log_mul (by exact_mod_cast Nat.ne_of_gt hChoosePos) (by positivity)]
      rw [hLogFactors] at hLogProd
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (lt_trans hn.1 hn.2)
    have hbReal : (a n : ℝ) + (b n : ℝ) = (n : ℝ) := by
      exact_mod_cast hbEq
    have hNum :
        Real.log (n.factorial : ℝ) - Real.log ((a n).factorial : ℝ) - Real.log ((b n).factorial : ℝ) =
          (Real.log (Nat.factorial n) - ((n : ℝ) * Real.log n - (n : ℝ))) -
            (Real.log (Nat.factorial (a n)) - ((a n : ℝ) * Real.log n - (a n : ℝ))) -
            (Real.log (Nat.factorial (b n)) - ((b n : ℝ) * Real.log n - (b n : ℝ))) := by
      -- Proof comment: the factorial logarithms are unchanged; only the linear `n`, `a n`, `b n`
      -- terms need the identity `a n + b n = n`.
      have hLinear :
          ((n : ℝ) * Real.log n - (n : ℝ)) =
            ((a n : ℝ) * Real.log n - (a n : ℝ)) +
              ((b n : ℝ) * Real.log n - (b n : ℝ)) := by
        calc
          ((n : ℝ) * Real.log n - (n : ℝ))
              = (((a n : ℝ) + (b n : ℝ)) * Real.log n - ((a n : ℝ) + (b n : ℝ))) := by
                  rw [hbReal]
          _ = ((a n : ℝ) * Real.log n - (a n : ℝ)) +
                ((b n : ℝ) * Real.log n - (b n : ℝ)) := by
                  ring
      rw [hLinear]
      ring
    calc
      Real.log (Nat.choose n (a n)) / n =
          (Real.log (n.factorial : ℝ) -
            Real.log ((a n).factorial : ℝ) - Real.log ((b n).factorial : ℝ)) / n := by
              rw [hLogChoose]
      _ =
          ((Real.log (Nat.factorial n) - ((n : ℝ) * Real.log n - (n : ℝ))) -
            (Real.log (Nat.factorial (a n)) - ((a n : ℝ) * Real.log n - (a n : ℝ))) -
            (Real.log (Nat.factorial (b n)) - ((b n : ℝ) * Real.log n - (b n : ℝ)))) / n := by
              rw [hNum]
      _ =
          ((Real.log (Nat.factorial n) - ((n : ℝ) * Real.log n - (n : ℝ))) / n) -
            ((Real.log (Nat.factorial (a n)) - ((a n : ℝ) * Real.log n - (a n : ℝ))) / n) -
              ((Real.log (Nat.factorial (b n)) - ((b n : ℝ) * Real.log n - (b n : ℝ))) / n) := by
                field_simp [hn0]
  have hRaw :
      Tendsto
        (fun n : ℕ ↦
          ((Real.log (Nat.factorial n) - ((n : ℝ) * Real.log n - (n : ℝ))) / n) -
            ((Real.log (Nat.factorial (a n)) - ((a n : ℝ) * Real.log n - (a n : ℝ))) / n) -
              ((Real.log (Nat.factorial (b n)) - ((b n : ℝ) * Real.log n - (b n : ℝ))) / n))
        atTop
        (𝓝
          ((0 : ℝ) - (((1 + x) / 2) * Real.log ((1 + x) / 2)) -
            (((1 - x) / 2) * Real.log ((1 - x) / 2)))) := by
    exact (hFactorialN.sub hFactorialA).sub hFactorialB
  have hEntropy :
      (0 : ℝ) - (((1 + x) / 2) * Real.log ((1 + x) / 2)) -
          (((1 - x) / 2) * Real.log ((1 - x) / 2)) =
        Real.log 2 - bernoulliCramerRateFunction x := by
    -- Proof comment: rewrite the normalized probabilities `((1 ± x) / 2)` by extracting the
    -- common `log 2` contribution.
    have hLogP : Real.log ((1 + x) / 2) = Real.log (1 + x) - Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num : (2 : ℝ) ≠ 0)]
    have hLogQ : Real.log ((1 - x) / 2) = Real.log (1 - x) - Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hLogP, hLogQ, bernoulliCramerRateFunction]
    ring
  have hEntropy' :
      -(((1 + x) / 2) * Real.log ((1 + x) / 2)) -
          (((1 - x) / 2) * Real.log ((1 - x) / 2)) =
        Real.log 2 - bernoulliCramerRateFunction x := by
    simpa using hEntropy
  simpa [hEntropy'] using hRaw.congr' hRewrite.symm

/-- After isolating the endpoint `x = 1`, the strict-interior choose-tail
logarithm is the only remaining asymptotic input. -/
private theorem upperTailChooseTailLog_tendstoRate {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto
      (fun n : ℕ ↦
        ENNReal.log
            (((2 : ENNReal) ^ n)⁻¹ *
              Finset.sum (Finset.Icc (Nat.ceil (((n : ℝ) * (1 + x)) / 2)) n)
                (fun k ↦ (Nat.choose n k : ENNReal))) /
          n)
      atTop
      (𝓝 (-rademacherCramerRateFunction x)) := by
  let a : ℕ → ℕ := fun n ↦ Nat.ceil (((n : ℝ) * (1 + x)) / 2)
  let first : ℕ → ENNReal := fun n ↦ (Nat.choose n (a n) : ENNReal)
  let tail : ℕ → ENNReal := fun n ↦
    Finset.sum (Finset.Icc (a n) n) (fun k ↦ (Nat.choose n k : ENNReal))
  let lowerE : ℕ → EReal := fun n ↦ ENNReal.log (((2 : ENNReal) ^ n)⁻¹ * first n) / n
  let upperE : ℕ → EReal := fun n ↦
    ENNReal.log (((2 : ENNReal) ^ n)⁻¹ * ((n + 1 : ENNReal) * first n)) / n
  have hInterior :
      ∀ᶠ n : ℕ in atTop, 0 < a n ∧ a n < n := by
    simpa [a] using upperTailIndex_eventually_strictInterior hx0 hx1
  have hChooseLimit :
      Tendsto (fun n : ℕ ↦ Real.log (Nat.choose n (a n)) / n) atTop
        (𝓝 (Real.log 2 - bernoulliCramerRateFunction x)) := by
    simpa [a] using upperTailLogChoose_tendstoEntropy hx0 hx1
  have hErrorLimit :
      Tendsto (fun n : ℕ ↦ Real.log (n + 1) / n) atTop (𝓝 0) := by
    have hBase :
        Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) := by
      -- Proof comment: logarithmic growth is negligible compared with the linear scale `n`.
      simpa [Function.comp_def, pow_one] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop
    have hMain :
        Tendsto (fun n : ℕ ↦ Real.log (n + 1) / (n + 1 : ℝ)) atTop (𝓝 0) := by
      -- Proof comment: `log (n + 1)` is still sublinear, even after shifting the index by one.
      refine (hBase.comp (tendsto_add_atTop_nat 1)).congr' ?_
      filter_upwards with n
      simp [Function.comp, Nat.cast_add]
    have hRatio :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / n)) atTop (𝓝 (1 : ℝ)) := by
      have hRatioEq :
          (fun n : ℕ ↦ ((n + 1 : ℝ) / n)) =ᶠ[atTop] fun n : ℕ ↦ 1 + 1 / (n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by
          exact_mod_cast Nat.ne_of_gt (Nat.succ_le_iff.mp hn)
        field_simp [hn0]
      have hSum :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
        simpa using
          (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) :
            Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 ((1 : ℝ) + 0)))
      exact hSum.congr' hRatioEq.symm
    have hRewrite :
        (fun n : ℕ ↦ Real.log (n + 1) / n) =
          fun n : ℕ ↦ (Real.log (n + 1) / (n + 1 : ℝ)) * ((n + 1 : ℝ) / n) := by
      funext n
      by_cases hn : n = 0
      · subst hn
        norm_num
      · have hn0 : (n : ℝ) ≠ 0 := by
          exact_mod_cast Nat.ne_of_gt (Nat.pos_iff_ne_zero.mpr hn)
        field_simp [hn0]
    simpa [hRewrite] using hMain.mul hRatio
  have hlogTwo : ENNReal.log (2 : ENNReal) = (Real.log 2 : EReal) := by
    rw [ENNReal.log_pos_real]
    · norm_num
    · norm_num
    · simp
  have hLowerEq :
      lowerE =ᶠ[atTop]
        fun n : ℕ ↦ ((-Real.log 2 + Real.log (Nat.choose n (a n)) / n : ℝ) : EReal) := by
    -- Proof comment: once the first binomial coefficient is strictly positive, the logarithm of
    -- the `2^{-n}`-weighted first term is exactly `-log 2 + log choose / n`.
    filter_upwards [hInterior] with n hn
    have hnPos : 0 < n := lt_trans hn.1 hn.2
    have hnNonneg : (0 : EReal) ≤ n := by
      exact_mod_cast Nat.zero_le n
    have hnBot : (n : EReal) ≠ ⊥ := by
      simpa using (EReal.coe_ne_bot (n : ℝ))
    have hnTop : (n : EReal) ≠ ⊤ := by
      simpa using (EReal.coe_ne_top (n : ℝ))
    have hnZero : (n : EReal) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hnPos
    have hChoosePos : 0 < Nat.choose n (a n) := Nat.choose_pos (Nat.le_of_lt hn.2)
    have hChooseLog :
        ENNReal.log (first n) = (Real.log (Nat.choose n (a n)) : EReal) := by
      calc
        ENNReal.log (first n) = (Real.log (ENNReal.toReal (first n)) : EReal) := by
          exact ENNReal.log_pos_real
            (by simpa [first] using
              (show ((Nat.choose n (a n) : ENNReal) ≠ 0) from by
                exact_mod_cast Nat.ne_of_gt hChoosePos))
            (by simp [first])
        _ = (Real.log (Nat.choose n (a n)) : EReal) := by
          simp [first]
    have hNegMul :
        -((n : EReal) * (Real.log 2 : EReal)) = (-(Real.log 2 : EReal)) * n := by
      rw [neg_mul, mul_comm]
    have hDivCast :
        ((Real.log (Nat.choose n (a n)) : EReal) / n) =
          ((Real.log (Nat.choose n (a n)) / n : ℝ) : EReal) := by
      rfl
    dsimp [lowerE, first]
    rw [ENNReal.log_mul_add, ENNReal.log_inv, ENNReal.log_pow, hlogTwo, hChooseLog,
      EReal.add_div_of_nonneg_right hnNonneg, hNegMul,
      ← EReal.mul_div (-(Real.log 2 : EReal)) (n : EReal) (n : EReal),
      EReal.div_self hnBot hnTop hnZero, mul_one, hDivCast]
  have hUpperEq :
      upperE =ᶠ[atTop]
        fun n : ℕ ↦
          ((-Real.log 2 + Real.log (Nat.choose n (a n)) / n + Real.log (n + 1) / n : ℝ) : EReal) :=
      by
    -- Proof comment: the logarithm of the upper squeeze term contributes one extra factor
    -- `log (n + 1) / n`.
    filter_upwards [hInterior] with n hn
    have hnPos : 0 < n := lt_trans hn.1 hn.2
    have hnNonneg : (0 : EReal) ≤ n := by
      exact_mod_cast Nat.zero_le n
    have hnBot : (n : EReal) ≠ ⊥ := by
      simpa using (EReal.coe_ne_bot (n : ℝ))
    have hnTop : (n : EReal) ≠ ⊤ := by
      simpa using (EReal.coe_ne_top (n : ℝ))
    have hnZero : (n : EReal) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hnPos
    have hChoosePos : 0 < Nat.choose n (a n) := Nat.choose_pos (Nat.le_of_lt hn.2)
    have hChooseLog :
        ENNReal.log (first n) = (Real.log (Nat.choose n (a n)) : EReal) := by
      calc
        ENNReal.log (first n) = (Real.log (ENNReal.toReal (first n)) : EReal) := by
          exact ENNReal.log_pos_real
            (by simpa [first] using
              (show ((Nat.choose n (a n) : ENNReal) ≠ 0) from by
                exact_mod_cast Nat.ne_of_gt hChoosePos))
            (by simp [first])
        _ = (Real.log (Nat.choose n (a n)) : EReal) := by
          simp [first]
    have hLenLog :
        ENNReal.log (n + 1 : ENNReal) = (Real.log (((n + 1 : ℕ) : ℝ)) : EReal) := by
      have hLenToReal : ENNReal.toReal (n + 1 : ENNReal) = ((n + 1 : ℕ) : ℝ) := by
        simpa using (ENNReal.toReal_natCast (n + 1))
      calc
        ENNReal.log (n + 1 : ENNReal) = (Real.log (ENNReal.toReal (n + 1 : ENNReal)) : EReal) := by
          exact ENNReal.log_pos_real (by simp) (by simp)
        _ = (Real.log (((n + 1 : ℕ) : ℝ)) : EReal) := by
          rw [hLenToReal]
    have hNegMul :
        -((n : EReal) * (Real.log 2 : EReal)) = (-(Real.log 2 : EReal)) * n := by
      rw [neg_mul, mul_comm]
    have hDivChoose :
        ((Real.log (Nat.choose n (a n)) : EReal) / n) =
          ((Real.log (Nat.choose n (a n)) / n : ℝ) : EReal) := by
      rfl
    have hDivLen :
        ((Real.log (((n + 1 : ℕ) : ℝ)) : EReal) / n) =
          ((Real.log (((n + 1 : ℕ) : ℝ)) / n : ℝ) : EReal) := by
      rfl
    dsimp [upperE, first]
    rw [ENNReal.log_mul_add, ENNReal.log_inv, ENNReal.log_pow, hlogTwo, ENNReal.log_mul_add,
      hLenLog, hChooseLog, EReal.add_div_of_nonneg_right hnNonneg,
      EReal.add_div_of_nonneg_right hnNonneg, hNegMul,
      ← EReal.mul_div (-(Real.log 2 : EReal)) (n : EReal) (n : EReal),
      EReal.div_self hnBot hnTop hnZero, mul_one, hDivLen, hDivChoose]
    simp [add_left_comm, add_comm]
  have hCenter :
      -Real.log 2 + (Real.log 2 - bernoulliCramerRateFunction x) =
        -bernoulliCramerRateFunction x := by
    ring
  have hLowerLimit :
      Tendsto lowerE atTop (𝓝 ((-bernoulliCramerRateFunction x : ℝ) : EReal)) := by
    have hLowerReal :
        Tendsto
          (fun n : ℕ ↦ -Real.log 2 + Real.log (Nat.choose n (a n)) / n)
          atTop
          (𝓝 (-bernoulliCramerRateFunction x)) := by
      simpa only [hCenter] using (tendsto_const_nhds (x := -Real.log 2)).add hChooseLimit
    exact (EReal.tendsto_coe.2 hLowerReal).congr' hLowerEq.symm
  have hUpperLimit :
      Tendsto upperE atTop (𝓝 ((-bernoulliCramerRateFunction x : ℝ) : EReal)) := by
    have hUpperReal :
        Tendsto
          (fun n : ℕ ↦ -Real.log 2 + Real.log (Nat.choose n (a n)) / n + Real.log (n + 1) / n)
          atTop
          (𝓝 (-bernoulliCramerRateFunction x)) := by
      simpa only [hCenter, add_zero] using
        ((tendsto_const_nhds (x := -Real.log 2)).add hChooseLimit).add hErrorLimit
    exact (EReal.tendsto_coe.2 hUpperReal).congr' hUpperEq.symm
  have hLowerLe :
      ∀ᶠ n : ℕ in atTop,
        lowerE n ≤
          ENNReal.log (((2 : ENNReal) ^ n)⁻¹ * tail n) / n := by
    -- Proof comment: the first term of the tail is a lower bound for the whole tail.
    filter_upwards with n
    have hFirstLe : first n ≤ tail n := (binomialTailFirstTerm_bounds hx0 n).1
    have hScaled :
        ((2 : ENNReal) ^ n)⁻¹ * first n ≤ ((2 : ENNReal) ^ n)⁻¹ * tail n :=
      mul_le_mul_right hFirstLe (((2 : ENNReal) ^ n)⁻¹)
    exact EReal.div_le_div_right_of_nonneg (by positivity) (ENNReal.log_le_log hScaled)
  have hUpperLe :
      ∀ᶠ n : ℕ in atTop,
        ENNReal.log (((2 : ENNReal) ^ n)⁻¹ * tail n) / n ≤ upperE n := by
    -- Proof comment: the full tail is bounded above by `(n + 1)` times its first term.
    filter_upwards with n
    have hTailLe :
        tail n ≤ (n + 1 : ENNReal) * first n := (binomialTailFirstTerm_bounds hx0 n).2
    have hScaled :
        ((2 : ENNReal) ^ n)⁻¹ * tail n ≤ ((2 : ENNReal) ^ n)⁻¹ * ((n + 1 : ENNReal) * first n) :=
      mul_le_mul_right hTailLe (((2 : ENNReal) ^ n)⁻¹)
    exact EReal.div_le_div_right_of_nonneg (by positivity) (ENNReal.log_le_log hScaled)
  have hCore :
      Tendsto
        (fun n : ℕ ↦ ENNReal.log (((2 : ENNReal) ^ n)⁻¹ * tail n) / n)
        atTop
        (𝓝 ((-bernoulliCramerRateFunction x : ℝ) : EReal)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowerLimit hUpperLimit hLowerLe hUpperLe
  have hRate :
      ((-bernoulliCramerRateFunction x : ℝ) : EReal) = -rademacherCramerRateFunction x := by
    have habs : |x| ≤ 1 := by
      rw [abs_of_nonneg hx0]
      linarith
    simpa using congrArg Neg.neg (rademacherCramerRateFunction_of_abs_le_one habs).symm
  simpa [tail, a, hRate] using hCore

-- Proof sketch: combine the i.i.d. Rademacher hypotheses with the exact binomial-tail formula for
-- `partialSum X n`, estimate the tail by the maximal binomial coefficient, and then apply
-- Stirling's formula to identify the exponential rate as `rademacherCramerRateFunction`.
/-- For an i.i.d. real Rademacher sequence and `x ≥ 0`, the logarithm of
`P[Sₙ ≥ x * n]` divided by `n` converges in `EReal` to the negative Rademacher Cramér rate.
Here `Sₙ` is the sum of the first `n` coordinates `X₀ + ⋯ + Xₙ₋₁`. -/
theorem rademacher_partialSum_largeDeviation_upperTail
    (hX_iid : IsIID X P)
    (hX0_law :
      HasLaw (X 0) rademacherRealMeasure P)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto
      (fun n : ℕ ↦ ENNReal.log (P {ω | x * n ≤ partialSum X n ω}) / n)
      atTop
      (𝓝 (-rademacherCramerRateFunction x)) := by
  have hSigns :
      ∀ n : ℕ, ∀ᵐ ω ∂P, X n ω = -1 ∨ X n ω = 1 := by
    -- Proof comment: every coordinate is supported on `{-1, 1}`, which is the pathwise input
    -- needed for the trivial `x > 1` branch and for the later Boolean-cube counting step.
    intro n
    exact rademacherCoordinate_ae_eq_pm_one (P := P) (X := X) hX_iid hX0_law n
  have hPartialUpper :
      ∀ n : ℕ, ∀ᵐ ω ∂P, partialSum X n ω ≤ n := by
    -- Proof comment: the coordinatewise support control upgrades inductively to a bound on every
    -- finite partial sum.
    exact partialSum_le_prefixLength_ae (P := P) (X := X) hSigns
  have hChooseTail :
      ∀ n : ℕ,
        P {ω | x * n ≤ partialSum X n ω} =
          ((2 : ENNReal) ^ n)⁻¹ *
            Finset.sum (Finset.Icc (Nat.ceil (((n : ℝ) * (1 + x)) / 2)) n)
              (fun k ↦ (Nat.choose n k : ENNReal)) := by
    -- Proof comment: this is the exact discrete source formula after transporting the event to the
    -- uniform Boolean cube.
    intro n
    exact rademacherUpperTail_eq_chooseTail (P := P) (X := X) hX_iid hX0_law n hx
  by_cases hx1 : x ≤ 1
  · by_cases hxeq : x = 1
    · subst hxeq
      -- Proof comment: at the endpoint `x = 1`, only the single all-ones path contributes, so the
      -- probability is exactly `2^{-n}`.
      have hRateOne : -rademacherCramerRateFunction (1 : ℝ) = (-(Real.log 2 : EReal)) := by
        rw [rademacherCramerRateFunction_of_abs_le_one (x := (1 : ℝ)) (by norm_num),
          bernoulliCramerRateFunction_one]
      have hEventually :
          (fun n : ℕ ↦ ENNReal.log (P {ω | (1 : ℝ) * n ≤ partialSum X n ω}) / n) =ᶠ[atTop]
            fun _ : ℕ ↦ (-(Real.log 2 : EReal)) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
        have hceilReal : ((((n : ℝ) * (1 + (1 : ℝ))) / 2 : ℝ)) = n := by
          ring
        have hceil : Nat.ceil (((n : ℝ) * (1 + (1 : ℝ))) / 2) = n := by
          simp [hceilReal]
        have hlogTwo : ENNReal.log (2 : ENNReal) = (Real.log 2 : EReal) := by
          rw [ENNReal.log_pos_real]
          · norm_num
          · norm_num
          · simp
        have hn_bot : (n : EReal) ≠ ⊥ := by
          simpa using (EReal.coe_ne_bot (n : ℝ))
        have hn_top : (n : EReal) ≠ ⊤ := by
          simpa using (EReal.coe_ne_top (n : ℝ))
        have hn_zero : (n : EReal) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt hn_pos)
        have hnegMul :
            -((n : EReal) * (Real.log 2 : EReal)) = (-(Real.log 2 : EReal)) * n := by
          rw [neg_mul, mul_comm]
        -- Proof comment: once the choose tail collapses to the singleton coefficient
        -- `Nat.choose n n = 1`, the logarithm is exactly `-n * log 2`, and dividing by `n`
        -- cancels the prefactor.
        rw [hChooseTail n, hceil, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self]
        simp only [Nat.cast_one, mul_one]
        rw [ENNReal.log_inv, ENNReal.log_pow, hlogTwo, hnegMul,
          ← EReal.mul_div (-(Real.log 2 : EReal)) (n : EReal) (n : EReal),
          EReal.div_self hn_bot hn_top hn_zero, mul_one]
      rw [hRateOne]
      exact tendsto_const_nhds.congr' hEventually.symm
    · have hxlt1 : x < 1 := lt_of_le_of_ne hx1 hxeq
      refine (upperTailChooseTailLog_tendstoRate (x := x) hx hxlt1).congr' ?_
      filter_upwards with n
      rw [hChooseTail n]
  · have hx_gt_one : 1 < x := lt_of_not_ge hx1
    -- Proof comment: for `x > 1`, the pathwise bound `partialSum X n ≤ n` makes the upper-tail
    -- event eventually empty, so the logarithmic scale is `⊥`.
    have hRateAboveOne : -rademacherCramerRateFunction x = (⊥ : EReal) := by
      have habs : ¬ |x| ≤ 1 := by
        rw [abs_of_nonneg hx]
        linarith
      simp [rademacherCramerRateFunction, habs]
    have hEventually :
        (fun n : ℕ ↦ ENNReal.log (P {ω | x * n ≤ partialSum X n ω}) / n) =ᶠ[atTop]
          fun _ : ℕ ↦ (⊥ : EReal) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
      have hStrict : (n : ℝ) < x * n := by
        have hn_real : 0 < (n : ℝ) := by exact_mod_cast hn_pos
        nlinarith
      have hUpperAe : ∀ᵐ ω ∂P, ¬ (n : ℝ) < partialSum X n ω := by
        filter_upwards [hPartialUpper n] with ω hω
        linarith
      have hUpperNull : P {ω | (n : ℝ) < partialSum X n ω} = 0 := by
        simpa using (ae_iff.1 hUpperAe)
      have hSubset :
          {ω | x * n ≤ partialSum X n ω} ⊆ {ω | (n : ℝ) < partialSum X n ω} := by
        intro ω hω
        exact lt_of_lt_of_le hStrict hω
      have hProbZero : P {ω | x * n ≤ partialSum X n ω} = 0 :=
        measure_mono_null hSubset hUpperNull
      -- Proof comment: after the event measure is zero, the logarithm is `⊥`, and division by the
      -- positive length `n` leaves `⊥`.
      rw [hProbZero, ENNReal.log_zero]
      exact EReal.bot_div_of_pos_ne_top
        (by exact_mod_cast hn_pos)
        (by simpa using (EReal.coe_ne_top (n : ℝ)))
    rw [hRateAboveOne]
    exact tendsto_const_nhds.congr' hEventually.symm

end ProbabilityTheory
