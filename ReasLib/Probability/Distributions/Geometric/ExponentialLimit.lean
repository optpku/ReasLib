/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import ReasLib.Probability.Distributions.Geometric
public import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import ReasLib.Probability.CDF.Convergence

/-!
# Exponential limits of scaled geometric laws

Let `Xₙ` have the geometric law on the nonnegative integers with success
probability `pₙ ∈ (0, 1)`. The laws of `Xₙ / n` converge weakly to the
exponential law of rate `α > 0` exactly when `n pₙ → α`. The forward
implication uses the distribution function at zero and one. The reverse
implication follows by convergence of the geometric tails.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 13.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-- The geometric law on `ℕ` bundled as a probability measure. -/
private noncomputable def geometricProbabilityMeasure (p : ℝ) (hp_pos : 0 < p)
    (hp_lt_one : p < 1) : ProbabilityMeasure ℕ :=
  ⟨geometricMeasure ⟨p, ⟨hp_pos.le, hp_lt_one.le⟩⟩, inferInstance⟩

/-- The positive-rate exponential law bundled as a probability measure. -/
private noncomputable def expProbabilityMeasure (α : ℝ) (hα : 0 < α) : ProbabilityMeasure ℝ :=
  ⟨expMeasure α, isProbabilityMeasure_expMeasure hα⟩

/-- The scaled geometric law is the pushforward of the geometric
probability measure along `k ↦ k / n`. -/
private noncomputable def scaledGeometricProbabilityMeasure
    (p : ℕ+ → ℝ) (hp_pos : ∀ n, 0 < p n) (hp_lt_one : ∀ n, p n < 1) (n : ℕ+) :
    ProbabilityMeasure ℝ :=
  (geometricProbabilityMeasure (p n) (hp_pos n) (hp_lt_one n)).map
    (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))

/-- At zero, the scaled geometric CDF equals the success probability `p n`. -/
private lemma scaledGeometric_cdf_zero
    (p : ℕ+ → ℝ) (hp_pos : ∀ n, 0 < p n) (hp_lt_one : ∀ n, p n < 1) (n : ℕ+) :
    cdf (scaledGeometricProbabilityMeasure p hp_pos hp_lt_one n : Measure ℝ) 0 = p n := by
  let q : unitInterval := ⟨p n, ⟨(hp_pos n).le, (hp_lt_one n).le⟩⟩
  have hq : q ≠ 0 := fun h ↦ (hp_pos n).ne' (congrArg Subtype.val h)
  change cdf ((geometricMeasure q).map (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))) 0 = p n
  -- The floor term is zero, so the mass comes from the atom at zero.
  rw [cdf_geometricMeasure_map_div q hq _ (by positivity)]
  simp [q]

/-- At one, the scaled geometric CDF equals `1 - (1 - p n)^((n : ℕ) + 1)`. -/
private lemma scaledGeometric_cdf_one
    (p : ℕ+ → ℝ) (hp_pos : ∀ n, 0 < p n) (hp_lt_one : ∀ n, p n < 1) (n : ℕ+) :
    cdf (scaledGeometricProbabilityMeasure p hp_pos hp_lt_one n : Measure ℝ) 1 =
      1 - (1 - p n) ^ ((n : ℕ) + 1) := by
  let q : unitInterval := ⟨p n, ⟨(hp_pos n).le, (hp_lt_one n).le⟩⟩
  have hq : q ≠ 0 := fun h ↦ (hp_pos n).ne' (congrArg Subtype.val h)
  change cdf ((geometricMeasure q).map (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))) 1 = _
  -- At one the floor term is `n`.
  rw [cdf_geometricMeasure_map_div q hq _ (by positivity)]
  simp [q]

/-- The exponential CDF has the continuous form `1 - exp (-(α * max x 0))`. -/
private lemma expProbabilityMeasure_cdf_eq_max (α : ℝ) (hα : 0 < α) (x : ℝ) :
    cdf ((expProbabilityMeasure α hα : ProbabilityMeasure ℝ) : Measure ℝ) x =
      1 - Real.exp (-(α * max x 0)) := by
  -- Proof comment: this packages the left and right branches of the exponential cdf into one
  -- continuous expression through `max x 0`.
  by_cases hx : 0 ≤ x
  · simpa [expProbabilityMeasure, hx, max_eq_left hx] using cdf_expMeasure_eq hα x
  · have hx' : x < 0 := lt_of_not_ge hx
    simpa [expProbabilityMeasure, hx, hx', max_eq_right (le_of_lt hx')] using cdf_expMeasure_eq hα x

/-- The CDF of a positive-rate exponential law is continuous at every real point. -/
private lemma continuousAt_expProbabilityMeasure_cdf (α : ℝ) (hα : 0 < α) (x : ℝ) :
    ContinuousAt (cdf ((expProbabilityMeasure α hα : ProbabilityMeasure ℝ) : Measure ℝ)) x := by
  -- Proof comment: rewrite the cdf through the continuous `max`-normal form and appeal to
  -- continuity of `exp`.
  have hEq :
      cdf ((expProbabilityMeasure α hα : ProbabilityMeasure ℝ) : Measure ℝ) =
        fun y : ℝ ↦ 1 - Real.exp (-(α * max y 0)) := by
    funext y
    exact expProbabilityMeasure_cdf_eq_max α hα y
  rw [hEq]
  have hcont : Continuous fun y : ℝ ↦ 1 - Real.exp (-(α * max y 0)) := by
    refine continuous_const.sub ?_
    exact
      Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.max continuous_const)).neg)
  exact hcont.continuousAt

/-- Reindexing a `ℕ+`-sequence along `Nat.succPNat` preserves its
`atTop` limit. -/
private lemma tendsto_pnat_atTop_iff_succPNat {β : Type*} [TopologicalSpace β]
    {f : ℕ+ → β} {l : Filter β} :
    Tendsto f atTop l ↔ Tendsto (fun n : ℕ ↦ f (Nat.succPNat n)) atTop l := by
  constructor
  · intro hf
    -- Proof comment: compose the `ℕ+`-indexed limit with the order isomorphism `ℕ ≃o ℕ+`.
    simpa [OrderIso.pnatIsoNat_symm_apply, Function.comp_def] using
      hf.comp OrderIso.pnatIsoNat.symm.tendsto_atTop
  · intro hf
    -- Proof comment: compose the shifted sequence with `PNat.natPred` to recover the original
    -- `ℕ+`-indexing.
    have hcomp := hf.comp OrderIso.pnatIsoNat.tendsto_atTop
    convert hcomp using 1
    ext n
    simp

/-- For `0 ≤ u < 1 / 2`, the remainder in the expansion
`Real.log (1 - u) = -u + O(u^2)` is bounded by `2 * u^2`. -/
private lemma logOneSub_add_abs_le_two_mul_sq {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1 / 2) :
    |Real.log (1 - u) + u| ≤ 2 * u ^ 2 := by
  -- Proof comment: instantiate the standard Taylor-remainder estimate with one term, then bound
  -- the denominator `1 - u` from below by `1 / 2`.
  have hu1 : |u| < 1 := by
    rw [abs_of_nonneg hu0]
    linarith
  have hbase := Real.abs_log_sub_add_sum_range_le (x := u) hu1 1
  have hbase' : |Real.log (1 - u) + u| ≤ u ^ 2 / (1 - u) := by
    simpa [abs_of_nonneg hu0, add_comm, add_left_comm, add_assoc, pow_two] using hbase
  have hhalf : (1 / 2 : ℝ) ≤ 1 - u := by
    linarith
  have hinv : (1 - u)⁻¹ ≤ 2 := by
    simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 / 2 by norm_num) hhalf
  have hbound : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
    rw [div_eq_mul_inv]
    have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg u)
    simpa [two_mul, mul_comm, mul_left_comm, mul_assoc] using hmul
  exact le_trans hbase' hbound

/-- A bounded scaled product `mₙ qₙ` makes the logarithmic
remainder `mₙ * (log (1 - qₙ) + qₙ)` negligible when `qₙ → 0`. -/
private lemma tendsto_mul_logOneSub_add_of_boundedScaledRate
    (m q : ℕ → ℝ) (C : ℝ) (hq_zero : Tendsto q atTop (𝓝 0))
    (hq_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ q n)
    (hq_half : ∀ᶠ n : ℕ in atTop, q n < 1 / 2)
    (hBound : ∀ᶠ n : ℕ in atTop, |m n * q n| ≤ C) :
    Tendsto (fun n : ℕ ↦ m n * (Real.log (1 - q n) + q n)) atTop (𝓝 0) := by
  -- Proof comment: first bound the logarithmic remainder by `2 * qₙ²`, then absorb one `qₙ`
  -- into the bounded scaled product `mₙ qₙ` and squeeze the absolute value to zero.
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hQuad : ∀ᶠ n : ℕ in atTop, |Real.log (1 - q n) + q n| ≤ 2 * (q n) ^ 2 := by
    filter_upwards [hq_nonneg, hq_half] with n hq0 hqhalf
    exact logOneSub_add_abs_le_two_mul_sq hq0 hqhalf
  have hAbsBound :
      ∀ᶠ n : ℕ in atTop, |m n * (Real.log (1 - q n) + q n)| ≤ |m n * q n| * |2 * q n| := by
    filter_upwards [hq_nonneg, hQuad] with n hq0 hn
    rw [abs_mul]
    have hq_abs : |q n| = q n := abs_of_nonneg hq0
    have h2q_abs : |2 * q n| = 2 * q n := abs_of_nonneg (by positivity)
    have hle : |Real.log (1 - q n) + q n| ≤ q n * (2 * q n) := by
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hn
    calc
      |m n| * |Real.log (1 - q n) + q n| ≤ |m n| * (q n * (2 * q n)) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = (|m n| * q n) * (2 * q n) := by ring
      _ = |m n * q n| * |2 * q n| := by
        rw [abs_mul, hq_abs, h2q_abs]
  have hQg0 : Tendsto (fun n : ℕ ↦ |2 * q n|) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ ↦ 2 * q n) atTop (𝓝 (2 * 0)) :=
      (tendsto_const_nhds.mul hq_zero)
    simpa using this.abs
  have hBound' : ∀ᶠ n : ℕ in atTop, |(fun n : ℕ ↦ |m n * q n|) n| ≤ |C| := by
    filter_upwards [hBound] with n hn
    simpa [abs_abs] using hn.trans (le_abs_self C)
  have hprod0 : Tendsto (fun n : ℕ ↦ |m n * q n| * |2 * q n|) atTop (𝓝 0) :=
    bdd_le_mul_tendsto_zero' |C| hBound' hQg0
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hAbsBound hprod0

/-- For `u < 1 / 2`, the logarithmic decrement
`-log (1 - u)` dominates `u`. -/
private lemma self_le_neg_logOneSub {u : ℝ} (hu : u < 1 / 2) :
    u ≤ -Real.log (1 - u) := by
  -- Proof comment: apply the standard upper bound `log y ≤ y - 1` at `y = 1 - u`.
  have hpos : 0 < 1 - u := by linarith
  have hlog : Real.log (1 - u) ≤ -u := by
    simpa using (Real.log_le_sub_one_of_pos hpos)
  linarith

/-- Under convergence of the shifted scaled rates to `α`, the geometric tails
at each nonnegative threshold `x` converge to `exp (-(α * x))`. -/
private lemma tendsto_scaledGeometricTail_of_rateLimitNat
    (α : ℝ) (p : ℕ+ → ℝ) (hp_pos : ∀ n, 0 < p n) (hp_lt_one : ∀ n, p n < 1)
    (hRate : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * p (Nat.succPNat n)) atTop (𝓝 α))
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (1 - p (Nat.succPNat n)) ^ (Nat.floor (((n + 1 : ℝ) * x)) + 1))
      atTop (𝓝 (Real.exp (-(α * x)))) := by
  -- Proof comment: write the exponent as `mₙ = ⌊(n + 1) x⌋ + 1`, show that
  -- `mₙ / (n + 1) → x`, deduce `mₙ qₙ → α x`, and then exponentiate the logarithmic asymptotic.
  let q : ℕ → ℝ := fun n ↦ p (Nat.succPNat n)
  let N : ℕ → ℝ := fun n ↦ n + 1
  let mNat : ℕ → ℕ := fun n ↦ Nat.floor (N n * x) + 1
  let m : ℕ → ℝ := fun n ↦ mNat n
  let a : ℕ → ℝ := fun n ↦ m n / N n
  have hNAtTop : Tendsto N atTop atTop := by
    -- Proof comment: the shifted index `n + 1` still tends to infinity.
    simpa [N] using
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hInv : Tendsto (fun n : ℕ ↦ 1 / N n) atTop (𝓝 0) := by
    -- Proof comment: reciprocals of `n + 1` vanish at infinity.
    simpa [N] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0))
  have hZero : Tendsto q atTop (𝓝 0) := by
    -- Proof comment: divide the convergent scaled rates by `n + 1`.
    have hProd :
        Tendsto (fun n : ℕ ↦ (N n * q n) * (1 / N n)) atTop (𝓝 0) := by
      simpa using hRate.mul hInv
    convert hProd using 1
    ext n
    field_simp [N]
  have hHalf : ∀ᶠ n : ℕ in atTop, q n < 1 / 2 := by
    -- Proof comment: once `qₙ → 0`, the Taylor neighborhood `qₙ < 1 / 2` is eventually valid.
    simpa [q] using hZero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hNonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ q n := by
    -- Proof comment: positivity of the geometric parameter gives nonnegativity on every index.
    exact Eventually.of_forall fun n ↦ (hp_pos (Nat.succPNat n)).le
  have hFloorRatio :
      Tendsto (fun n : ℕ ↦ ((Nat.floor (N n * x) : ℕ) : ℝ) / N n) atTop (𝓝 x) := by
    -- Proof comment: `⌊(n + 1) x⌋ / (n + 1)` has the same limit `x` as the exact ratio.
    simpa [N, mul_comm, Function.comp_def] using (tendsto_nat_floor_mul_div_atTop hx).comp hNAtTop
  have hRatio :
      Tendsto a atTop (𝓝 x) := by
    -- Proof comment: adding the negligible correction `1 / (n + 1)` converts the floor ratio into
    -- `mₙ / (n + 1)`.
    have hEq :
        a = fun n : ℕ ↦ ((Nat.floor (N n * x) : ℕ) : ℝ) / N n + 1 / N n := by
      funext n
      simp [a, m, mNat, N, add_div]
    rw [hEq]
    simpa using hFloorRatio.add hInv
  have hScaled :
      Tendsto (fun n : ℕ ↦ m n * q n) atTop (𝓝 (α * x)) := by
    -- Proof comment: multiply the convergent rate `(n + 1) qₙ` by the convergent ratio
    -- `mₙ / (n + 1)`.
    have hEq :
        (fun n : ℕ ↦ m n * q n) = fun n : ℕ ↦ a n * (N n * q n) := by
      funext n
      calc
        m n * q n = (m n / N n) * (N n * q n) := by
          field_simp [N]
        _ = a n * (N n * q n) := by
          simp [a]
    rw [hEq]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hRatio.mul hRate
  have hScaledBound :
      ∀ᶠ n : ℕ in atTop, |m n * q n| ≤ |α * x| + 1 := by
    -- Proof comment: the convergent scaled sequence `mₙ qₙ` is eventually bounded.
    have hNear :
        ∀ᶠ n : ℕ in atTop, |m n * q n - α * x| < 1 := by
      exact hScaled.eventually (Metric.ball_mem_nhds (α * x) (by norm_num))
    filter_upwards [hNear] with n hn
    have htriangle :
        |m n * q n| ≤ |m n * q n - α * x| + |α * x| := by
      calc
        |m n * q n| = |(m n * q n - α * x) + α * x| := by ring_nf
        _ ≤ |m n * q n - α * x| + |α * x| := abs_add_le _ _
    have hle : |m n * q n - α * x| + |α * x| ≤ |α * x| + 1 := by
      linarith [le_of_lt hn]
    exact htriangle.trans hle
  have hRemainder :
      Tendsto (fun n : ℕ ↦ m n * (Real.log (1 - q n) + q n)) atTop (𝓝 0) :=
    tendsto_mul_logOneSub_add_of_boundedScaledRate m q (|α * x| + 1) hZero hNonneg hHalf
      hScaledBound
  have hScaledLog :
      Tendsto (fun n : ℕ ↦ m n * Real.log (1 - q n)) atTop (𝓝 (-(α * x))) := by
    -- Proof comment: the quadratic remainder is negligible, so the logarithmic exponent has limit
    -- `-(α x)`.
    have hEq :
        (fun n : ℕ ↦ m n * Real.log (1 - q n)) =
          (fun n : ℕ ↦ m n * (Real.log (1 - q n) + q n) - m n * q n) := by
      funext n
      ring
    rw [hEq]
    simpa using hRemainder.sub hScaled
  have hExp :
      Tendsto (fun n : ℕ ↦ Real.exp (m n * Real.log (1 - q n))) atTop
        (𝓝 (Real.exp (-(α * x)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hScaledLog
  have hEqExp :
      (fun n : ℕ ↦ (1 - q n) ^ mNat n) = fun n : ℕ ↦ Real.exp (m n * Real.log (1 - q n)) := by
    -- Proof comment: rewrite the natural power using `exp (log (1 - qₙ))`.
    funext n
    have hpos : 0 < 1 - q n := sub_pos.2 (hp_lt_one (Nat.succPNat n))
    rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
    congr 1
    simp [m, mNat, mul_comm]
  have hTargetEq :
      (fun n : ℕ ↦ (1 - p (Nat.succPNat n)) ^ (Nat.floor (((n + 1 : ℝ) * x)) + 1)) =
        (fun n : ℕ ↦ (1 - q n) ^ mNat n) := by
    funext n
    simp [q, N, mNat]
  rw [hTargetEq, hEqExp]
  exact hExp

/-- Once the shifted success probabilities vanish and the unit-step
geometric tails converge to `exp (-α)`, the shifted rates converge to `α`. -/
private lemma rateLimit_of_zeroMass_and_unitTailNat
    (α : ℝ) (p : ℕ+ → ℝ) (hp_pos : ∀ n, 0 < p n) (hp_lt_one : ∀ n, p n < 1)
    (hZero : Tendsto (fun n : ℕ ↦ p (Nat.succPNat n)) atTop (𝓝 0))
    (hUnitTail :
      Tendsto (fun n : ℕ ↦ (1 - p (Nat.succPNat n)) ^ (n + 2)) atTop
        (𝓝 (Real.exp (-α)))) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * p (Nat.succPNat n)) atTop (𝓝 α) := by
  -- Proof comment: take logarithms of the convergent tail, convert the logarithm back to the
  -- linear term `-(n + 2) * pₙ` using the quadratic remainder estimate, and then subtract the
  -- already-known `pₙ → 0`.
  let q : ℕ → ℝ := fun n ↦ p (Nat.succPNat n)
  let m : ℕ → ℝ := fun n ↦ n + 2
  have hHalf : ∀ᶠ n : ℕ in atTop, q n < 1 / 2 := by
    -- Proof comment: the success probabilities vanish, so eventually they lie in the Taylor
    -- neighborhood where the logarithmic remainder estimate is valid.
    simpa [q] using hZero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hNonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ q n := by
    -- Proof comment: positivity of the geometric parameter gives nonnegativity on every index.
    exact Eventually.of_forall fun n ↦ (hp_pos (Nat.succPNat n)).le
  have hLogTail :
      Tendsto (fun n : ℕ ↦ Real.log ((1 - q n) ^ (n + 2))) atTop (𝓝 (-α)) := by
    -- Proof comment: the logarithm is continuous at the positive limit `exp (-α)`.
    simpa [Real.log_exp] using hUnitTail.log (Real.exp_ne_zero (-α))
  have hScaledLog :
      Tendsto (fun n : ℕ ↦ m n * Real.log (1 - q n)) atTop (𝓝 (-α)) := by
    -- Proof comment: rewrite `log ((1 - qₙ)^(n+2))` as `(n + 2) * log (1 - qₙ)`.
    simpa [m, q, Real.log_pow, mul_comm] using hLogTail
  have hScaledLogBound :
      ∀ᶠ n : ℕ in atTop, |m n * Real.log (1 - q n)| ≤ |α| + 1 := by
    -- Proof comment: every convergent real sequence is eventually bounded.
    have hNear :
        ∀ᶠ n : ℕ in atTop, |m n * Real.log (1 - q n) - (-α)| < 1 := by
      exact hScaledLog.eventually (Metric.ball_mem_nhds (-α) (by norm_num))
    filter_upwards [hNear] with n hn
    have htriangle :
        |m n * Real.log (1 - q n)| ≤ |m n * Real.log (1 - q n) - (-α)| + |-α| := by
      calc
        |m n * Real.log (1 - q n)|
            = |(m n * Real.log (1 - q n) - (-α)) + (-α)| := by ring_nf
        _ ≤ |m n * Real.log (1 - q n) - (-α)| + |-α| := abs_add_le _ _
    have hle : |m n * Real.log (1 - q n) - (-α)| + |-α| ≤ |α| + 1 := by
      have hle' : |m n * Real.log (1 - q n) - (-α)| ≤ 1 := le_of_lt hn
      have habsα : |-α| = |α| := abs_neg α
      linarith
    exact htriangle.trans hle
  have hScaledBound :
      ∀ᶠ n : ℕ in atTop, |m n * q n| ≤ |α| + 1 := by
    -- Proof comment: for small `qₙ`, the quantity `-log (1 - qₙ)` dominates `qₙ`, so the bounded
    -- logarithmic scale controls the boundedness of `(n + 2) * qₙ`.
    filter_upwards [hHalf, hScaledLogBound] with n hqhalf hlogbound
    have hq0 : 0 ≤ q n := (hp_pos (Nat.succPNat n)).le
    have hm_nonneg : 0 ≤ m n := by positivity
    have hq_le : q n ≤ -Real.log (1 - q n) := self_le_neg_logOneSub hqhalf
    have hlog_nonneg : 0 ≤ -Real.log (1 - q n) := by
      linarith
    have hmul_le : m n * q n ≤ -(m n * Real.log (1 - q n)) := by
      have := mul_le_mul_of_nonneg_left hq_le hm_nonneg
      simpa [m, mul_comm, mul_left_comm, mul_assoc] using this
    have habs_log :
        |m n * Real.log (1 - q n)| = -(m n * Real.log (1 - q n)) := by
      have hnonpos : m n * Real.log (1 - q n) ≤ 0 := by
        have hlog_le_zero : Real.log (1 - q n) ≤ 0 := by
          have hpos : 0 < 1 - q n := sub_pos.2 (hp_lt_one (Nat.succPNat n))
          have hle_one : 1 - q n ≤ 1 := by linarith
          exact Real.log_nonpos hpos.le hle_one
        exact mul_nonpos_of_nonneg_of_nonpos hm_nonneg hlog_le_zero
      exact abs_of_nonpos hnonpos
    have habs_q : |m n * q n| = m n * q n := abs_of_nonneg (mul_nonneg hm_nonneg hq0)
    rw [habs_q]
    exact hmul_le.trans (by simpa [habs_log] using hlogbound)
  have hRemainder :
      Tendsto (fun n : ℕ ↦ m n * (Real.log (1 - q n) + q n)) atTop (𝓝 0) :=
    tendsto_mul_logOneSub_add_of_boundedScaledRate m q (|α| + 1) hZero hNonneg hHalf hScaledBound
  have hRateTwo :
      Tendsto (fun n : ℕ ↦ m n * q n) atTop (𝓝 α) := by
    -- Proof comment: the remainder tends to zero, so `mₙ qₙ` and `-mₙ log (1 - qₙ)` have the
    -- same limit.
    have hEq :
        (fun n : ℕ ↦ m n * q n) =
          (fun n : ℕ ↦ m n * (Real.log (1 - q n) + q n) - m n * Real.log (1 - q n)) := by
      funext n
      ring
    rw [hEq]
    simpa using hRemainder.sub hScaledLog
  have hFinalEq :
      (fun n : ℕ ↦ (n + 1 : ℝ) * q n) =
        (fun n : ℕ ↦ m n * q n - q n) := by
    -- Proof comment: split off one copy of `qₙ` from `(n + 2) * qₙ`.
    funext n
    simp [m]
    ring
  rw [hFinalEq]
  simpa [q] using hRateTwo.sub hZero

/-- For geometric laws with success probabilities `0 < p n < 1`, the laws scaled by
`k ↦ k / n` converge weakly to the exponential law of positive rate `α` exactly when
`n * p n → α` as the positive integer `n` tends to infinity. -/
theorem tendsto_scaledGeometric_iff
    (α : ℝ) (hα : 0 < α) (p : ℕ+ → ℝ) (hp_pos : ∀ n, 0 < p n)
    (hp_lt_one : ∀ n, p n < 1) :
    Tendsto
      (fun n : ℕ+ ↦
        ProbabilityMeasure.mapAEMeasurable
          (⟨geometricMeasure ⟨p n, ⟨(hp_pos n).le, (hp_lt_one n).le⟩⟩, inferInstance⟩ :
            ProbabilityMeasure ℕ)
          ((measurable_of_countable fun k : ℕ ↦ (k : ℝ) / (n : ℝ)).aemeasurable))
      atTop
      (𝓝 (⟨expMeasure α, isProbabilityMeasure_expMeasure hα⟩ : ProbabilityMeasure ℝ)) ↔
    Tendsto (fun n : ℕ+ ↦ (n : ℝ) * p n) atTop (𝓝 α) := by
  -- Compute the CDFs of the pushforwards and use the geometric tail limit
  -- `(1 - pₙ)^(⌊n x⌋ + 1) → exp (-α * x)` at nonnegative thresholds.
  change Tendsto (scaledGeometricProbabilityMeasure p hp_pos hp_lt_one) atTop
    (𝓝 (expProbabilityMeasure α hα)) ↔ _
  let νs : ℕ → ProbabilityMeasure ℝ :=
    fun n ↦ scaledGeometricProbabilityMeasure p hp_pos hp_lt_one (Nat.succPNat n)
  let ν : ProbabilityMeasure ℝ := expProbabilityMeasure α hα
  have hweakNat_iff :
      Tendsto νs atTop (𝓝 ν) ↔
        ∀ x : ℝ,
          ContinuousAt (cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) x →
            Tendsto (fun n ↦ cdf ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) x) atTop
              (𝓝 (cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ) x)) :=
    ProbabilityMeasure.tendsto_iff_cdf_tendsto
  have hscaledCdf (n : ℕ+) (x : ℝ) :
      cdf (scaledGeometricProbabilityMeasure p hp_pos hp_lt_one n : Measure ℝ) x =
        if x < 0 then 0 else 1 - (1 - p n) ^ (Nat.floor ((n : ℝ) * x) + 1) := by
    let q : unitInterval := ⟨p n, ⟨(hp_pos n).le, (hp_lt_one n).le⟩⟩
    have hq : q ≠ 0 := fun h ↦ (hp_pos n).ne' (congrArg Subtype.val h)
    change cdf ((geometricMeasure q).map (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))) x = _
    exact cdf_geometricMeasure_map_div q hq _ (by positivity) x
  constructor
  · intro hWeak
    have hWeakNat : Tendsto νs atTop (𝓝 ν) := by
      -- Proof comment: transport the weak convergence statement to the shifted `ℕ` indexing.
      simpa [νs, ν] using
        (tendsto_pnat_atTop_iff_succPNat
          (f := fun n ↦ scaledGeometricProbabilityMeasure p hp_pos hp_lt_one n)
          (l := 𝓝 (expProbabilityMeasure α hα))).1 hWeak
    have hν_zero : cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ) 0 = 0 := by
      simpa [ν] using expProbabilityMeasure_cdf_eq_max α hα 0
    have hν_one : cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ) 1 = 1 - Real.exp (-α) := by
      simpa [ν] using expProbabilityMeasure_cdf_eq_max α hα 1
    have hcdf := hweakNat_iff.1 hWeakNat
    have hZero :
        Tendsto (fun n : ℕ ↦ p (Nat.succPNat n)) atTop (𝓝 0) := by
      -- Proof comment: evaluate the converging cdfs at the continuity point `0`.
      have hzeroCdf :=
        hcdf 0 (by simpa [ν] using continuousAt_expProbabilityMeasure_cdf α hα 0)
      have hzeroCdf' :
          Tendsto (fun n : ℕ ↦ p (Nat.succPNat n)) atTop
            (𝓝 (cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ) 0)) := by
        simpa [νs, scaledGeometric_cdf_zero] using hzeroCdf
      simpa [hν_zero] using hzeroCdf'
    have hUnitTail :
        Tendsto (fun n : ℕ ↦ (1 - p (Nat.succPNat n)) ^ (n + 2)) atTop (𝓝 (Real.exp (-α))) := by
      -- Proof comment: evaluate at `1`, then subtract the cdf from `1` to isolate the geometric
      -- tail term.
      have honeCdf :=
        hcdf 1 (by simpa [ν] using continuousAt_expProbabilityMeasure_cdf α hα 1)
      have htailCdf :
          Tendsto
            (fun n : ℕ ↦ 1 - cdf ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) 1)
            atTop
            (𝓝 (1 - cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ) 1)) :=
        tendsto_const_nhds.sub honeCdf
      have htailCdf' :
          Tendsto
            (fun n : ℕ ↦ (1 - p (Nat.succPNat n)) ^ (n + 2))
            atTop
            (𝓝 (1 - cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ) 1)) := by
        simpa [νs, scaledGeometric_cdf_one] using htailCdf
      simpa [hν_one] using htailCdf'
    have hRateNat :=
      rateLimit_of_zeroMass_and_unitTailNat α p hp_pos hp_lt_one hZero hUnitTail
    exact
      (tendsto_pnat_atTop_iff_succPNat
        (f := fun n : ℕ+ ↦ (n : ℝ) * p n) (l := 𝓝 α)).2
        (by simpa using hRateNat)
  · intro hRate
    have hRateNat :
        Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * p (Nat.succPNat n)) atTop (𝓝 α) := by
      -- Proof comment: switch from the positive-natural index to the ordinary natural index.
      simpa using
        (tendsto_pnat_atTop_iff_succPNat
          (f := fun n : ℕ+ ↦ (n : ℝ) * p n) (l := 𝓝 α)).1 hRate
    have hcdf :
        ∀ x : ℝ,
          ContinuousAt (cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) x →
            Tendsto (fun n ↦ cdf ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) x) atTop
              (𝓝 (cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ) x)) := by
      intro x _
      by_cases hx_neg : x < 0
      · -- Proof comment: for negative thresholds both the scaled geometric and exponential cdfs
        -- are already identically zero.
        have hsrc :
            (fun n : ℕ ↦ cdf ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) x) =
              fun _ : ℕ ↦ 0 := by
          funext n
          simp [νs, hscaledCdf, hx_neg]
        have htarget : cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ) x = 0 := by
          simpa [ν, hx_neg, max_eq_right (le_of_lt hx_neg)] using
            expProbabilityMeasure_cdf_eq_max α hα x
        simp [hsrc, htarget]
      · have hx_nonneg : 0 ≤ x := le_of_not_gt hx_neg
        have htail :
            Tendsto
              (fun n : ℕ ↦
                (1 - p (Nat.succPNat n)) ^ (Nat.floor (((n + 1 : ℝ) * x)) + 1))
              atTop (𝓝 (Real.exp (-(α * x)))) :=
          tendsto_scaledGeometricTail_of_rateLimitNat α p hp_pos hp_lt_one hRateNat hx_nonneg
        have hsrc :
            (fun n : ℕ ↦ cdf ((νs n : ProbabilityMeasure ℝ) : Measure ℝ) x) =
              (fun n : ℕ ↦
                1 - (1 - p (Nat.succPNat n)) ^ (Nat.floor (((n + 1 : ℝ) * x)) + 1)) := by
          funext n
          simp [νs, hscaledCdf, hx_neg]
        have htarget :
            cdf ((ν : ProbabilityMeasure ℝ) : Measure ℝ) x = 1 - Real.exp (-(α * x)) := by
          simpa [ν, hx_nonneg, max_eq_left hx_nonneg] using
            expProbabilityMeasure_cdf_eq_max α hα x
        simpa [hsrc, htarget] using (tendsto_const_nhds.sub htail)
    have hWeakNat : Tendsto νs atTop (𝓝 ν) := hweakNat_iff.2 hcdf
    simpa [νs, ν] using
      (tendsto_pnat_atTop_iff_succPNat
        (f := fun n ↦ scaledGeometricProbabilityMeasure p hp_pos hp_lt_one n)
        (l := 𝓝 (expProbabilityMeasure α hα))).2 hWeakNat

end ProbabilityTheory
