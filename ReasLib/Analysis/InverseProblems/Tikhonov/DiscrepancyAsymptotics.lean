/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.DiscrepancyBenchmark
public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk.Optimality
public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Series
import ReasLib.Analysis.InverseProblems.Tikhonov.Balance
import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk
import ReasLib.Analysis.SpecialFunctions.KernelMoment.Asymptotics
import ReasLib.Analysis.SpecialFunctions.KernelMomentEvaluation
import ReasLib.Analysis.SpecialFunctions.Logarithm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics of the Tikhonov discrepancy balance

The scalar power-law model gives a renormalized balance of the signal and
removed-noise series. The balance yields full parameter equivalents in the
nonsaturated, critical, and saturated regimes.
-/

public section

noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators
namespace TikhonovDiscrepancy
namespace SequenceModel
open TikhonovEstimation TikhonovEstimation.PowerRisk

/-- At parameter `x`, the signal contribution to the squared residual after
removing the noise baseline is `x ^ 2` times this spectral sum. -/
@[expose] def bias (b c p q x : ℝ) : ℝ :=
  ∑' k, powerSequence b q k * powerSequence c p k / (powerSequence c p k + x) ^ 2

/-- Noise removed by the Tikhonov filter, relative to the unfiltered baseline. -/
@[expose] def noise (c p x : ℝ) : ℝ :=
  ∑' k, powerSequence c p k * (2 * x + powerSequence c p k) /
    (powerSequence c p k + x) ^ 2

/-- Exact renormalized discrepancy balance for the power-law sequence model.
On the positive parameter tail, the squared parameter times the signal factor
equals the noise variance per sample times the removed-noise factor. In the
summable regime this is an identity between convergent scalar series. The
scalar formulation is independent of a Hilbert-space white-noise model. -/
@[expose] def HasBalance (b c p q σ : ℝ) (α : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, 0 < α n ∧
    α n ^ 2 * bias b c p q (α n) = noiseLevel σ n * noise c p (α n)

/-- The signal series converges for a positive parameter, positive scales,
and decay exponents greater than one. -/
lemma summable_bias {b c p q x : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hp : 1 < p) (hq : 1 < q) (hx : 0 < x) :
    Summable (fun k ↦ powerSequence b q k * powerSequence c p k /
      (powerSequence c p k + x) ^ 2) := by
  apply Summable.of_nonneg_of_le (fun k ↦ by dsimp [powerSequence]; positivity)
    (fun k ↦ ?_) ((summable_powerSequence (scale := b) hq).mul_left (c / x ^ 2))
  have ha : 0 ≤ powerSequence b q k := by dsimp [powerSequence]; positivity
  have hd : 0 ≤ powerSequence c p k := by dsimp [powerSequence]; positivity
  have hdc := powerSequence_le hc (by linarith : 0 < p) k
  calc
    _ ≤ powerSequence b q k * c / x ^ 2 := by gcongr; linarith
    _ = _ := by ring

/-- For a nonnegative eigenvalue `d` and positive parameter `x`, the
removed-noise term is bounded by `(2 / x) * d`. -/
lemma noise_term_bound {d x : ℝ} (hd : 0 ≤ d) (hx : 0 < x) :
    d * (2 * x + d) / (d + x) ^ 2 ≤ (2 / x) * d := by
  apply (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < d + x))).2
  have hm : d * (2 * x + d) * x ≤ 2 * d * (d + x) ^ 2 := by
    nlinarith [mul_nonneg hd (sq_nonneg d), mul_nonneg (sq_nonneg d) hx.le]
  apply (mul_le_mul_iff_left₀ hx).1
  convert! hm using 1
  field_simp

/-- The removed-noise series converges for a positive parameter and spectral
scale when the spectral decay exponent exceeds one. -/
lemma summable_noise {c p x : ℝ} (hc : 0 < c) (hp : 1 < p) (hx : 0 < x) :
    Summable (fun k ↦ powerSequence c p k * (2 * x + powerSequence c p k) /
      (powerSequence c p k + x) ^ 2) := by
  apply Summable.of_nonneg_of_le (fun k ↦ by dsimp [powerSequence]; positivity)
    (fun k ↦ noise_term_bound (by dsimp [powerSequence]; positivity) hx)
    ((summable_powerSequence (scale := c) hp).mul_left (2 / x))

/-- With positive scales and decay exponents greater than one, the scalar
discrepancy balance forces the parameter sequence to tend to zero. -/
lemma balance_tendsto_zero {b c p q σ : ℝ} {α : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q)
    (hbal : HasBalance b c p q σ α) : Tendsto α atTop (𝓝 0) := by
  have hα := hbal.mono fun _ h ↦ h.1
  apply tendsto_order.2
  constructor
  · intro ε hε
    exact hα.mono fun _ hn ↦ hε.trans hn
  · intro ε hε
    let L := ε * b * c * (ε / (c + ε)) ^ 2
    have hL : 0 < L := by dsimp [L]; positivity
    have hsmall : ∀ᶠ n in atTop,
        2 * noiseLevel σ n * (∑' k, powerSequence c p k) < L := by
      have ht := (noiseLevel_tendsto σ).const_mul 2 |>.mul_const
        (∑' k, powerSequence c p k)
      simp only [mul_zero, zero_mul] at ht
      exact ht.eventually (gt_mem_nhds hL)
    filter_upwards [hbal, hsmall] with n hn hsmalln
    obtain ⟨hn, hbn⟩ := hn
    by_contra hnlt
    have hεn : ε ≤ α n := le_of_not_gt hnlt
    have hB : b * c / (c + α n) ^ 2 ≤ bias b c p q (α n) := by
      simpa only [powerSequence, bias, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] using
        (summable_bias hb hc hp hq hn).le_tsum 0
          (fun k _ ↦ by dsimp [powerSequence]; positivity)
    have hV : noise c p (α n) ≤ (2 / α n) * (∑' k, powerSequence c p k) := by
      rw [noise, ← tsum_mul_left]
      exact (summable_noise hc hp hn).tsum_le_tsum
        (fun k ↦ noise_term_bound (by dsimp [powerSequence]; positivity) hn)
        ((summable_powerSequence (scale := c) hp).mul_left _)
    have hbound : α n ^ 2 * (b * c / (c + α n) ^ 2) ≤
        noiseLevel σ n * ((2 / α n) * (∑' k, powerSequence c p k)) := by
      calc
        _ ≤ α n ^ 2 * bias b c p q (α n) := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
        _ = noiseLevel σ n * noise c p (α n) := hbn
        _ ≤ _ := mul_le_mul_of_nonneg_left hV (noiseLevel_nonneg σ n)
    have hr : ε / (c + ε) ≤ α n / (c + α n) := by
      apply (div_le_div_iff₀ (by positivity : 0 < c + ε)
        (by positivity : 0 < c + α n)).2
      nlinarith
    have hLbound : L ≤ α n * b * c * (α n / (c + α n)) ^ 2 := by
      dsimp [L]
      gcongr
    have hbound' : α n * b * c * (α n / (c + α n)) ^ 2 ≤
        2 * noiseLevel σ n * (∑' k, powerSequence c p k) := by
      have hm := mul_le_mul_of_nonneg_right hbound hn.le
      convert! hm using 1 <;> field_simp
    exact (not_lt_of_ge (hLbound.trans hbound')) hsmalln

/-- For `c > 0`, the signal factor is `b / c` times the quadratic kernel
series at exponent `p - q` and parameter `x / c`, for any real `x`. -/
lemma bias_eq {b c p q x : ℝ} (hc : 0 < c) :
    bias b c p q x = (b / c) * KernelMoment.series p 2 (p - q) (x / c) := by
  unfold bias KernelMoment.series
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have hi : 0 < (k : ℝ) + 1 := by positivity
  have hz : ((k : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hi _).ne'
  have hpw : ((k : ℝ) + 1) ^ (p - q) =
      ((k : ℝ) + 1) ^ (-q) * ((k : ℝ) + 1) ^ p := by
    rw [← Real.rpow_add hi]
    congr 1
    ring
  dsimp [powerSequence]
  have hden : c / ((k : ℝ) + 1) ^ p + x =
      (c / ((k : ℝ) + 1) ^ p) * (1 + x / c * ((k : ℝ) + 1) ^ p) := by
    field_simp [hc.ne', hz]
  rw [Real.rpow_neg hi.le p, hpw, ← div_eq_mul_inv, hden, mul_pow]
  by_cases hzero : 1 + x / c * ((k : ℝ) + 1) ^ p = 0
  · simp [hzero]
  · field_simp [hc.ne', hz, hzero]

/-- For positive spectral scale and parameter and `p > 1`, the removed-noise
factor splits into quadratic kernel series at exponents `p` and zero. -/
lemma noise_eq {c p x : ℝ} (hc : 0 < c) (hp : 1 < p) (hx : 0 < x) :
    noise c p x = 2 * (x / c) * KernelMoment.series p 2 p (x / c) + KernelMoment.series p 2 0 (x / c) := by
  have hd : ∀ k, 0 ≤ powerSequence c p k := fun k ↦ by dsimp [powerSequence]; positivity
  have hsd := summable_powerSequence (scale := c) hp
  have hs₁ := SeriesRisk.summable_varianceMoment hd hsd hx 2
  have hs₂ : Summable (fun k ↦ powerSequence c p k ^ 2 / (powerSequence c p k + x) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (hs₁.mul_left c)
    have hk := hd k
    have hkc := powerSequence_le hc (by linarith : 0 < p) k
    have hden : 0 < (powerSequence c p k + x) ^ 2 := by positivity
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hden).2 (by nlinarith)
  have hsplit : noise c p x = 2 * x * SeriesRisk.varianceMoment (powerSequence c p) 2 x +
      ∑' k, powerSequence c p k ^ 2 / (powerSequence c p k + x) ^ 2 := by
    unfold noise SeriesRisk.varianceMoment
    simp_rw [show ∀ k, powerSequence c p k * (2 * x + powerSequence c p k) /
      (powerSequence c p k + x) ^ 2 = 2 * x *
      (powerSequence c p k / (powerSequence c p k + x) ^ 2) +
      powerSequence c p k ^ 2 / (powerSequence c p k + x) ^ 2 by intro k; ring]
    rw [((hs₁.mul_left _).tsum_add hs₂), tsum_mul_left]
  rw [hsplit, varianceMoment_eq hc 2 (Or.inl rfl)]
  have h₂ : (∑' k, powerSequence c p k ^ 2 / (powerSequence c p k + x) ^ 2) =
      KernelMoment.series p 2 0 (x / c) := by
    apply tsum_congr
    intro k
    have hi : 0 < (k : ℝ) + 1 := by positivity
    have hz : ((k : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hi _).ne'
    dsimp [powerSequence]
    have hden : c / ((k : ℝ) + 1) ^ p + x =
        (c / ((k : ℝ) + 1) ^ p) * (1 + x / c * ((k : ℝ) + 1) ^ p) := by
      field_simp [hc.ne', hz]
    have hkernel : 0 < 1 + x / c * ((k : ℝ) + 1) ^ p := by positivity
    rw [Real.rpow_neg hi.le p, Real.rpow_zero, ← div_eq_mul_inv, hden, mul_pow]
    field_simp [hc.ne', hz, hkernel.ne']
  have hscale : 2 * x * (c / c ^ 2) = 2 * (x / c) := by
    field_simp [hc.ne']
  rw [h₂, ← mul_assoc, hscale]
  norm_num

/-- The quadratic kernel integral constant for the removed-noise factor
normalized by the parameter to the power `1 / p`. -/
@[expose] def noiseConstant (c p : ℝ) : ℝ :=
  c ^ (1 / p) * (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0)

/-- The normalized removed-noise constant is positive for `c > 0` and `p > 1`. -/
lemma noiseConstant_pos {c p : ℝ} (hc : 0 < c) (hp : 1 < p) :
    0 < noiseConstant c p := by
  have h₁ := KernelMoment.integral_pos (p := p) (s := p) (j := 2) (by linarith) (by norm_num; linarith)
  have h₀ := KernelMoment.integral_pos (p := p) (s := 0) (j := 2) (by norm_num) (by norm_num; linarith)
  change 0 < c ^ (1 / p) * (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0)
  exact mul_pos (Real.rpow_pos_of_pos hc _) (by linarith)

/-- For `c > 0` and `p > 1`, the removed-noise factor multiplied by
`α n ^ (1 / p)` tends to the kernel constant as the positive parameter tends to zero. -/
lemma noise_normalized_tendsto {c p : ℝ} {α : ℕ → ℝ}
    (hc : 0 < c) (hp : 1 < p)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ α n ^ (1 / p) * noise c p (α n)) atTop
      (𝓝 (noiseConstant c p)) := by
  have hp0 : 0 < p := by linarith
  have h₁ := KernelMoment.normalized_series_tendsto (j := 2) (s := p) hc hp0
    (by linarith) (by norm_num; linarith) hα hαpos
  have h₀ := KernelMoment.normalized_series_tendsto (j := 2) (s := 0) hc hp0
    (by norm_num) (by norm_num; linarith) hα hαpos
  have hscale : (2 / c) * c ^ ((p + 1) / p) = 2 * c ^ (1 / p) := by
    rw [show (p + 1) / p = 1 + 1 / p by field_simp, Real.rpow_add hc, Real.rpow_one]
    field_simp
  have ht := (h₁.const_mul (2 / c)).add h₀
  rw [← mul_assoc, hscale] at ht
  have hconst : 2 * c ^ (1 / p) * KernelMoment.integral p 2 p +
      c ^ ((0 + 1) / p) * KernelMoment.integral p 2 0 = noiseConstant c p := by
    dsimp [noiseConstant]
    norm_num
    ring
  rw [hconst] at ht
  apply ht.congr'
  filter_upwards [hαpos] with n hn
  rw [noise_eq hc hp hn]
  have hpow : α n ^ ((p + 1) / p) = α n ^ (1 / p) * α n := by
    rw [show (p + 1) / p = 1 / p + 1 by field_simp; ring,
      Real.rpow_add hn, Real.rpow_one]
  rw [hpow]
  norm_num
  ring

/-- Dividing the removed-noise factor by the parameter shifts the normalization
exponent to `1 + 1 / p` and preserves the limiting constant. -/
lemma divided_noise_tendsto {c p : ℝ} {α : ℕ → ℝ}
    (hc : 0 < c) (hp : 1 < p)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ α n ^ (1 + 1 / p) * (noise c p (α n) / α n)) atTop
      (𝓝 (noiseConstant c p)) := by
  apply (noise_normalized_tendsto hc hp hα hαpos).congr'
  filter_upwards [hαpos] with n hn
  rw [Real.rpow_add hn, Real.rpow_one]
  field_simp

/-- Canceling one factor of the eventually positive parameter gives the
discrepancy balance with the divided noise factor. -/
lemma divided_balance {b c p q σ : ℝ} {α : ℕ → ℝ}
    (hbal : HasBalance b c p q σ α) :
    ∀ᶠ n in atTop, α n * bias b c p q (α n) =
      noiseLevel σ n * (noise c p (α n) / α n) := by
  filter_upwards [hbal] with n hn
  rw [← mul_div_assoc]
  apply (eq_div_iff hn.1.ne').2
  nlinarith [hn.2]

/-- For positive scales and noise amplitude, `p, q > 1`, and `-1 < p - q`,
a balanced parameter sequence is asymptotic to the nonsaturated benchmark. -/
lemma nonsaturated {b c p q σ : ℝ} {α : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hs : -1 < p - q) (hbal : HasBalance b c p q σ α) :
    α ~[atTop] nonsaturatedParameterBenchmark b c p q σ := by
  have hp0 : 0 < p := by linarith
  have hα := balance_tendsto_zero hb hc hp hq hbal
  have hαpos := hbal.mono fun _ h ↦ h.1
  let u := (p - q + 1) / p
  let D := (b / c) * c ^ u * KernelMoment.integral p 2 (p - q)
  have hI : 0 < KernelMoment.integral p 2 (p - q) :=
    KernelMoment.integral_pos (by linarith) (by norm_num; linarith)
  have hD : 0 < D := mul_pos (mul_pos (div_pos hb hc) (Real.rpow_pos_of_pos hc _)) hI
  have hB : Tendsto (fun n ↦ α n ^ u * bias b c p q (α n)) atTop (𝓝 D) := by
    have ht := (KernelMoment.normalized_series_tendsto (j := 2) hc hp0 hs
      (by norm_num; linarith) hα hαpos).const_mul (b / c)
    simpa only [bias_eq hc, u, D, mul_assoc, mul_left_comm (b / c)] using ht
  have he : 1 + (1 + 1 / p) - u = (p + q) / p := by dsimp [u]; field_simp; ring
  have hexp : 1 / ((p + q) / p) = p / (p + q) := by field_simp
  have ht := rate_of_balance (u := u) (v := 1 + 1 / p)
    (by rw [he]; exact (div_pos (by linarith) hp0).ne')
    (noiseConstant_pos hc hp) hD (noiseLevel_nonneg σ) (noiseLevel_eventuallyPos hσ)
    hαpos hB (divided_noise_tendsto hc hp hα hαpos) (divided_balance hbal)
  rw [he, hexp] at ht
  have hbase : noiseConstant c p / D =
      ((2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0) /
        KernelMoment.integral p 2 (p - q)) * (c ^ (q / p) / b) := by
    have hpow : c ^ (q / p) * c ^ u = c * c ^ (1 / p) := by
      calc
        _ = c ^ (q / p + u) := (Real.rpow_add hc _ _).symm
        _ = c ^ (1 + 1 / p) := by
          congr 1
          dsimp [u]
          field_simp
          ring
        _ = c * c ^ (1 / p) := by rw [Real.rpow_add hc, Real.rpow_one]
    change (c ^ (1 / p) * (2 * KernelMoment.integral p 2 p +
      KernelMoment.integral p 2 0)) / ((b / c) * c ^ u * KernelMoment.integral p 2 (p - q)) = _
    field_simp [hI.ne', hb.ne', hc.ne', (Real.rpow_pos_of_pos hc u).ne']
    nlinarith [congrArg (fun t : ℝ ↦ t * (2 * KernelMoment.integral p 2 p +
      KernelMoment.integral p 2 0)) hpow]
  rw [hbase] at ht
  rw [funext (nonsaturatedParameterBenchmark_def b c p q σ)]
  simpa only [nonsaturatedConstant_def, noiseLevel] using ht

/-- For positive scales and noise amplitude, `p, q > 1`, and `p - q = -1`,
a balanced parameter sequence is asymptotic to the small logarithmic root. -/
lemma critical {b c p q σ : ℝ} {α : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hs : p - q = -1) (hbal : HasBalance b c p q σ α) :
    α ~[atTop] betaDiscrep b c p σ := by
  have hp0 : 0 < p := by linarith
  have hα := balance_tendsto_zero hb hc hp hq hbal
  have hαpos := hbal.mono fun _ h ↦ h.1
  have hB : Tendsto (fun n ↦ bias b c p q (α n) / (-Real.log (α n))) atTop
      (𝓝 (b / (c * p))) := by
    have ht := (KernelMoment.critical_series_tendsto (j := 2) hc hp0 (by norm_num; linarith)
      hα hαpos).const_mul (b / c)
    simpa only [bias_eq hc, hs, mul_div_assoc, mul_one_div, div_div] using ht
  have he : 1 + (1 + 1 / p) = (2 * p + 1) / p := by field_simp; ring
  have hroot : ∀ᶠ n in atTop,
      Real.logPower (1 + (1 + 1 / p)) (betaDiscrep b c p σ n) =
        (noiseConstant c p / (b / (c * p))) * noiseLevel σ n := by
    obtain ⟨N, hN⟩ := betaDiscrep_spec_largeIndex b c p σ hb hc hp hσ
    filter_upwards [Ici_mem_atTop (max N 1)] with n hn
    have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
    let m : ℕ+ := ⟨n, hn0⟩
    have hm : N ≤ (m : ℕ) := le_of_max_le_left hn
    have hrootEq := (betaDiscrepRootEquation_iff b c p σ m _).mp (hN m hm).2.2
    change -(betaDiscrep b c p σ n ^ ((2 * p + 1) / p)) *
      Real.log (betaDiscrep b c p σ n) = _ at hrootEq
    rw [he, Real.logPower_apply, mul_neg, ← neg_mul, hrootEq]
    have hpow : c ^ ((p + 1) / p) = c * c ^ (1 / p) := by
      rw [show (p + 1) / p = 1 + 1 / p by field_simp, Real.rpow_add hc, Real.rpow_one]
    rw [hpow]
    dsimp [noiseConstant, noiseLevel]
    change (σ ^ 2 / (n : ℝ)) * b⁻¹ * (c * c ^ (1 / p)) * p * _ =
      (c ^ (1 / p) * _) / (b / (c * p)) * (σ ^ 2 / (n : ℝ))
    field_simp [hb.ne', hc.ne', hp0.ne']
  exact critical_rate_of_balance (by positivity : 0 < 1 + (1 + 1 / p))
    (noiseConstant_pos hc hp) (div_pos hb (mul_pos hc hp0)) (noiseLevel_eventuallyPos hσ)
    hα hαpos (betaDiscrep_tendsto_zero b c p σ hb hc hp hσ)
    (betaDiscrep_eventually_pos b c p σ hb hc hp hσ) hB
    (divided_noise_tendsto hc hp hα hαpos) (divided_balance hbal) hroot

/-- For positive scales and noise amplitude, `p, q > 1`, and `p - q = -1`,
the quotient of a balanced parameter sequence by the critical discrepancy
benchmark tends to one as the data size tends to infinity. -/
theorem critical_div_tendsto_one {b c p q σ : ℝ} {α : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hs : p - q = -1) (hbal : HasBalance b c p q σ α) :
    Tendsto (fun n ↦ α n / betaDiscrep b c p σ n) atTop (𝓝 1) := by
  rw [show (fun n ↦ α n / betaDiscrep b c p σ n) = α / betaDiscrep b c p σ from
    (funext fun n ↦ Pi.div_apply α (betaDiscrep b c p σ) n).symm]
  exact (Asymptotics.isEquivalent_iff_tendsto_one
    (betaDiscrep_eventually_ne b c p σ hb hc hp hσ)).mp
    (critical hb hc hp hq hσ hs hbal)

/-- Source scalar for the saturated residual, which uses one inverse eigenvalue. -/
@[expose] def source (b c p q : ℝ) : ℝ :=
  (b / c) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (p - q)

/-- For positive scales and noise amplitude, `p, q > 1`, and `p - q < -1`,
a balanced parameter sequence is asymptotic to the saturated benchmark
with the specified positive source scalar `T`. -/
lemma saturated {b c p q σ T : ℝ} {α : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hs : p - q < -1) (hbal : HasBalance b c p q σ α)
    (hT : source b c p q = T) (hTpos : 0 < T) :
    α ~[atTop] saturatedParameterBenchmark c p σ T := by
  have hp0 : 0 < p := by linarith
  have hα := balance_tendsto_zero hb hc hp hq hbal
  have hαpos := hbal.mono fun _ h ↦ h.1
  have hρ : Tendsto (fun n ↦ α n / c) atTop (𝓝 0) := by simpa using hα.div_const c
  have hρpos : ∀ᶠ n in atTop, 0 ≤ α n / c :=
    hαpos.mono fun n hn ↦ (div_pos hn hc).le
  have hB : Tendsto (fun n ↦ α n ^ (0 : ℝ) * bias b c p q (α n)) atTop (𝓝 T) := by
    have ht := (KernelMoment.series_tendsto_at_zero (p := p) (j := 2) hs hρ hρpos).const_mul (b / c)
    change Tendsto _ _ (𝓝 (source b c p q)) at ht
    simpa only [Real.rpow_zero, one_mul, bias_eq hc, hT] using ht
  have he : 1 + (1 + 1 / p) - 0 = (2 * p + 1) / p := by field_simp; ring
  have hexp : 1 / ((2 * p + 1) / p) = p / (2 * p + 1) := by field_simp
  have ht := rate_of_balance (u := 0) (v := 1 + 1 / p)
    (by rw [he]; exact (div_pos (by linarith) hp0).ne')
    (noiseConstant_pos hc hp) hTpos (noiseLevel_nonneg σ) (noiseLevel_eventuallyPos hσ)
    hαpos hB (divided_noise_tendsto hc hp hα hαpos) (divided_balance hbal)
  rw [he, hexp] at ht
  rw [funext (saturatedParameterBenchmark_def c p σ T)]
  simpa only [saturatedConstant_def, noiseLevel, noiseConstant] using ht

end SequenceModel
end TikhonovDiscrepancy
