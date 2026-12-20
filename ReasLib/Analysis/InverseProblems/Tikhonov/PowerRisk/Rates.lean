/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk.Optimality
public import ReasLib.Analysis.InverseProblems.Tikhonov.Balance
import ReasLib.Analysis.SpecialFunctions.KernelMomentEvaluation
import ReasLib.Analysis.SpecialFunctions.Logarithm
import ReasLib.Analysis.SpecialFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rates for optimal Tikhonov parameters under power-law decay

For the exact power-law risk model, the optimal parameters and their spectral
risks have asymptotic equivalents in the nonsaturated, saturated, and critical
regimes.
-/

public section

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace TikhonovEstimation.PowerRisk

/-- For an eventually positive optimal parameter sequence `α` in the exact
power-law risk model, suppose the cubic bias is eventually nonzero and the quadratic
to cubic bias ratio tends to `T ≥ 0`. If `α` is equivalent to a nonnegative sequence
`β`, the spectral risk is equivalent to the noise level times `β ^ (-(p + 1) / p)`
with coefficient `varianceConstant c p 2 + varianceConstant c p 3 * T`. -/
lemma risk_equivalent_of_bias_ratio {objective : ℕ → ℝ → ℝ} {floor α β : ℕ → ℝ}
    {b c p q σ T : ℝ} (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n) (hβ : ∀ n, 0 ≤ β n)
    (hparam : α ~[atTop] β) (hT : 0 ≤ T)
    (hBn : ∀ᶠ n in atTop, biasFactor b c p q 3 (α n) ≠ 0)
    (hBratio : Tendsto (fun n ↦ biasFactor b c p q 2 (α n) /
      biasFactor b c p q 3 (α n)) atTop (𝓝 T)) :
    (fun n ↦ SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n) (α n)) ~[atTop]
      (fun n ↦ (varianceConstant c p 2 + varianceConstant c p 3 * T) * noiseLevel σ n *
        (β n) ^ (-((p + 1) / p))) := by
  have hz := optimality_tendsto_zero hb hc hp hq hmodel hmin hpos
  have hstat := stationary_of_optimality hb hc hp hq hmodel hmin hpos
  have hV₂ := variance_normalized_tendsto hc hp (j := 2) (Or.inl rfl) hz hpos
  have hV₃ := variance_normalized_tendsto hc hp (j := 3) (Or.inr rfl) hz hpos
  simp only [Nat.cast_ofNat, show ((2 : ℝ) - 1) * p = p by ring,
    show ((3 : ℝ) - 1) * p = 2 * p by ring] at hV₂ hV₃
  have hV₃' : Tendsto (fun n ↦ (α n) ^ ((p + 1) / p + 1) *
      SeriesRisk.varianceMoment (powerSequence c p) 3 (α n)) atTop (𝓝 (varianceConstant c p 3)) := by
    have hexp : (p + 1) / p + 1 = (2 * p + 1) / p := by field_simp; ring
    simpa only [hexp] using hV₃
  have hlim := risk_normalized_tendsto hpos (noiseLevel_eventuallyPos hσ) hBn hstat
    hBratio hV₂ hV₃'
  have hrisk : Tendsto (fun n ↦
      SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n) (α n) /
        (noiseLevel σ n * (α n) ^ (-((p + 1) / p)))) atTop
        (𝓝 (varianceConstant c p 2 + varianceConstant c p 3 * T)) := by
    apply hlim.congr'
    filter_upwards [hpos] with n hn
    rw [PowerRisk.risk_eq hb hc hp hq hn]
    simp only [biasFactor, mul_assoc]
  exact Asymptotics.isEquivalent_mul_rpow_of_div_tendsto
    (add_pos_of_pos_of_nonneg (varianceConstant_pos hc hp 2 (Or.inl rfl))
      (mul_nonneg (varianceConstant_pos hc hp 3 (Or.inr rfl)).le hT)) hβ hparam hrisk

section Nonsaturated

variable {objective : ℕ → ℝ → ℝ} {floor α : ℕ → ℝ} {b c p q σ : ℝ}
variable (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
variable (hmodel : HasPowerRiskModel objective floor b c p q σ)
variable (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
variable (hpos : ∀ᶠ n in atTop, 0 < α n) (hs : -1 < 2 * p - q)
include hb hc hp hq hσ hmodel hmin hpos hs

/-- In the exact power-law risk model with positive scales, `p, q > 1`, and
`2 * p - q > -1`, an eventually positive optimal parameter is asymptotic to the
nonsaturated benchmark with noise exponent `p / (p + q)`. -/
lemma parameter_nonsaturated : α ~[atTop] nonsaturatedParameterBenchmark b c p q σ := by
  have hz := optimality_tendsto_zero hb hc hp hq hmodel hmin hpos
  have hstat := stationary_of_optimality hb hc hp hq hmodel hmin hpos
  have hB := bias_normalized_tendsto (b := b) hc hp hq (j := 3) (Or.inr rfl) hs hz hpos
  have hV := variance_normalized_tendsto hc hp (j := 3) (Or.inr rfl) hz hpos
  simp only [Nat.cast_ofNat, show ((3 : ℝ) - 1) * p = 2 * p by ring] at hV
  have ha : 1 + (2 * p + 1) / p - (2 * p - q + 1) / p ≠ 0 := by
    have heq : 1 + (2 * p + 1) / p - (2 * p - q + 1) / p = (p + q) / p := by field_simp; ring
    rw [heq]
    exact (div_pos (by linarith) (by linarith)).ne'
  have heq : 1 / (1 + (2 * p + 1) / p - (2 * p - q + 1) / p) = p / (p + q) := by
    rw [show 1 + (2 * p + 1) / p - (2 * p - q + 1) / p = (p + q) / p by
      field_simp; ring, one_div_div]
  have ht := rate_of_balance ha (varianceConstant_pos hc hp 3 (Or.inr rfl))
    (biasConstant_pos hb hc hp hq hs 3 (Or.inr rfl)) (noiseLevel_nonneg σ)
    (noiseLevel_eventuallyPos hσ) hpos hB hV hstat
  change α ~[atTop] (fun n ↦ parameterConstantC1 b c p q *
    (noiseLevel σ n) ^ (p / (p + q)))
  simpa only [heq, varianceConstant_div_biasConstant hc, parameterConstantC1] using ht

/-- In the exact power-law risk model with positive scales, `p, q > 1`, and
`2 * p - q > -1`, the spectral risk at an eventually positive optimal parameter is
asymptotic to the nonsaturated error benchmark with noise exponent `(q - 1) / (p + q)`. -/
lemma risk_nonsaturated :
    (fun n ↦ SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n) (α n)) ~[atTop]
      nonsaturatedErrorBenchmark b c p q σ := by
  have hz := optimality_tendsto_zero hb hc hp hq hmodel hmin hpos
  have hB₂ := bias_normalized_tendsto (b := b) hc hp hq (j := 2) (Or.inl rfl) hs hz hpos
  have hB₃ := bias_normalized_tendsto (b := b) hc hp hq (j := 3) (Or.inr rfl) hs hz hpos
  have hD₃ := biasConstant_pos hb hc hp hq hs 3 (Or.inr rfl)
  have hratio := bias_ratio_of_scaled_limits hpos hD₃.ne' hB₂ hB₃
  have hBn : ∀ᶠ n in atTop, biasFactor b c p q 3 (α n) ≠ 0 := by
    filter_upwards [hB₃.eventually (lt_mem_nhds hD₃)] with n hn
    intro heq
    simp [heq] at hn
  let T := KernelMoment.integral p 2 (2 * p - q) / KernelMoment.integral p 3 (2 * p - q)
  have hT : biasConstant b c p q 2 / biasConstant b c p q 3 = T :=
    mul_div_mul_left _ _ (mul_pos hb (Real.rpow_pos_of_pos hc _)).ne'
  have hTp : 0 < T := div_pos
    (KernelMoment.integral_pos (by linarith only [hs]) (by norm_num; linarith))
    (KernelMoment.integral_pos (by linarith only [hs]) (by norm_num; linarith))
  have hA : 0 < parameterConstantC1 b c p q := by
    rw [parameterConstantC1, ← varianceConstant_div_biasConstant hc]
    exact Real.rpow_pos_of_pos (div_pos (varianceConstant_pos hc hp 3 (Or.inr rfl)) hD₃) _
  have hβ : ∀ n, 0 ≤ nonsaturatedParameterBenchmark b c p q σ n := fun n ↦
    mul_nonneg hA.le (Real.rpow_nonneg (noiseLevel_nonneg σ n) _)
  have heq := risk_equivalent_of_bias_ratio hb hc hp hq hσ hmodel hmin hpos hβ
    (parameter_nonsaturated hb hc hp hq hσ hmodel hmin hpos hs) hTp.le hBn
    (by simpa only [hT] using hratio)
  apply heq.congr_right
  filter_upwards [noiseLevel_eventuallyPos hσ] with n hn
  rw [nonsaturatedParameterBenchmark]
  dsimp only [noiseLevel] at hn ⊢
  rw [Real.mul_mul_scaled_rpow hA hn]
  have hexp : 1 - p / (p + q) * ((p + 1) / p) = (q - 1) / (p + q) := by
    field_simp [ne_of_gt (show 0 < p by linarith),
      ne_of_gt (show 0 < p + q by linarith), ne_of_gt (show 0 < 3 * p + 1 by linarith)]
    ring
  rw [hexp]
  simp only [nonsaturatedErrorBenchmark, errorConstantC3, varianceConstant, Nat.cast_ofNat]
  norm_num only
  dsimp [T, noiseLevel]
  ring

end Nonsaturated

section Saturated

variable {objective : ℕ → ℝ → ℝ} {floor α : ℕ → ℝ} {b c p q σ : ℝ}
variable (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
variable (hmodel : HasPowerRiskModel objective floor b c p q σ)
variable (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
variable (hpos : ∀ᶠ n in atTop, 0 < α n) (hs : 2 * p - q < -1)
include hb hc hp hq hσ hmodel hmin hpos hs

/-- In the exact power-law risk model with positive scales, `p, q > 1`, and
`2 * p - q < -1`, an eventually positive optimal parameter is asymptotic to the
saturated benchmark determined by the squared spectral source term, with noise
exponent `p / (3 * p + 1)`. -/
lemma parameter_saturated :
    α ~[atTop] saturatedParameterBenchmark c p σ (scalarSourceNormSq b c p q) := by
  have hz := optimality_tendsto_zero hb hc hp hq hmodel hmin hpos
  have hstat := stationary_of_optimality hb hc hp hq hmodel hmin hpos
  have hB₃ := bias_saturated_tendsto (b := b) hc (j := 3) hs hz hpos
  have hB : Tendsto (fun n ↦ (α n) ^ (0 : ℝ) * biasFactor b c p q 3 (α n)) atTop
      (𝓝 (scalarSourceNormSq b c p q)) := by simpa using hB₃
  have hV := variance_normalized_tendsto hc hp (j := 3) (Or.inr rfl) hz hpos
  simp only [Nat.cast_ofNat, show ((3 : ℝ) - 1) * p = 2 * p by ring] at hV
  have ha : 1 + (2 * p + 1) / p - 0 ≠ 0 := by
    have : 0 < (2 * p + 1) / p := div_pos (by linarith) (by linarith)
    linarith
  have hexp : 1 / (1 + (2 * p + 1) / p - 0) = p / (3 * p + 1) := by
    rw [show 1 + (2 * p + 1) / p - 0 = (3 * p + 1) / p by
      field_simp; ring, one_div_div]
  have ht := rate_of_balance ha (varianceConstant_pos hc hp 3 (Or.inr rfl))
    (source_pos hb hc hs) (noiseLevel_nonneg σ) (noiseLevel_eventuallyPos hσ) hpos hB hV hstat
  change α ~[atTop] (fun n ↦ parameterConstantC2 c p (scalarSourceNormSq b c p q) *
    (noiseLevel σ n) ^ (p / (3 * p + 1)))
  simpa only [hexp, parameterConstantC2, varianceConstant, Nat.cast_ofNat,
    show ((3 : ℝ) - 1) * p = 2 * p by ring] using ht

/-- In the exact power-law risk model with positive scales, `p, q > 1`, and
`2 * p - q < -1`, the spectral risk at an eventually positive optimal parameter is
asymptotic to the saturated error benchmark with noise exponent `2 * p / (3 * p + 1)`. -/
lemma risk_saturated :
    (fun n ↦ SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n) (α n)) ~[atTop]
      saturatedErrorBenchmark b c p q σ := by
  have hz := optimality_tendsto_zero hb hc hp hq hmodel hmin hpos
  have hA := source_pos hb hc hs
  have hB₂ := bias_saturated_tendsto (b := b) hc (j := 2) hs hz hpos
  have hB₃ := bias_saturated_tendsto (b := b) hc (j := 3) hs hz hpos
  have hBn : ∀ᶠ n in atTop, biasFactor b c p q 3 (α n) ≠ 0 :=
    (hB₃.eventually (lt_mem_nhds hA)).mono fun n hn ↦ hn.ne'
  have hratio : Tendsto (fun n ↦ biasFactor b c p q 2 (α n) /
      biasFactor b c p q 3 (α n)) atTop (𝓝 1) := by
    have ht := hB₂.div hB₃ hA.ne'
    simp only [div_self hA.ne'] at ht
    exact ht
  have hAp : 0 < parameterConstantC2 c p (scalarSourceNormSq b c p q) := by
    apply Real.rpow_pos_of_pos
    exact div_pos (by simpa only [varianceConstant, Nat.cast_ofNat,
      show ((3 : ℝ) - 1) * p = 2 * p by ring] using varianceConstant_pos hc hp 3 (Or.inr rfl)) hA
  have hβ : ∀ n, 0 ≤ saturatedParameterBenchmark c p σ (scalarSourceNormSq b c p q) n := fun n ↦
    mul_nonneg hAp.le (Real.rpow_nonneg (noiseLevel_nonneg σ n) _)
  have heq := risk_equivalent_of_bias_ratio hb hc hp hq hσ hmodel hmin hpos hβ
    (parameter_saturated hb hc hp hq hσ hmodel hmin hpos hs) zero_le_one hBn hratio
  apply heq.congr_right
  filter_upwards [noiseLevel_eventuallyPos hσ] with n hn
  rw [saturatedParameterBenchmark]
  dsimp only [noiseLevel] at hn ⊢
  rw [Real.mul_mul_scaled_rpow hAp hn]
  have hexp : 1 - p / (3 * p + 1) * ((p + 1) / p) = 2 * p / (3 * p + 1) := by
    field_simp [ne_of_gt (show 0 < p by linarith),
      ne_of_gt (show 0 < p + q by linarith), ne_of_gt (show 0 < 3 * p + 1 by linarith)]
    ring
  rw [hexp]
  simp only [saturatedErrorBenchmark, errorConstantC5, varianceConstant, Nat.cast_ofNat,
    scalarSourceNormSq]
  norm_num only
  dsimp [noiseLevel]
  ring

end Saturated

section Critical

variable {objective : ℕ → ℝ → ℝ} {floor α β : ℕ → ℝ} {b c p q σ : ℝ}
variable (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
variable (hmodel : HasPowerRiskModel objective floor b c p q σ)
variable (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
variable (hpos : ∀ᶠ n in atTop, 0 < α n) (hs : 2 * p - q = -1)
variable (hroot : IsCriticalBenchmark b c p σ β) (hβpos : ∀ n, 0 < β n)
variable (hβzero : Tendsto β atTop (𝓝 0))
include hb hc hp hq hσ hmodel hmin hpos hs hroot hβpos hβzero

/-- In the exact power-law risk model with positive scales, `p, q > 1`, and
`2 * p - q = -1`, an eventually positive optimal parameter is asymptotically
equivalent to a positive critical benchmark `β` satisfying the root equation
eventually and tending to zero. -/
lemma parameter_critical : α ~[atTop] β := by
  have hz := optimality_tendsto_zero hb hc hp hq hmodel hmin hpos
  have hstat := stationary_of_optimality hb hc hp hq hmodel hmin hpos
  have hp0 : 0 < p := by linarith
  have hB := bias_critical_tendsto (b := b) hc hp0 (j := 3) (by norm_num; linarith) hs hz hpos
  have hV := variance_normalized_tendsto hc hp (j := 3) (Or.inr rfl) hz hpos
  simp only [Nat.cast_ofNat, show ((3 : ℝ) - 1) * p = 2 * p by ring] at hV
  apply critical_rate_of_balance (by positivity : 0 < 1 + (2 * p + 1) / p)
    (varianceConstant_pos hc hp 3 (Or.inr rfl)) (div_pos hb (mul_pos (sq_pos_of_pos hc) hp0))
    (noiseLevel_eventuallyPos hσ) hz hpos hβzero (Eventually.of_forall hβpos) hB hV hstat
  have hexp : 1 + (2 * p + 1) / p = (3 * p + 1) / p := by field_simp; ring
  filter_upwards [hroot] with n hn
  change -(β n ^ ((3 * p + 1) / p)) * Real.log (β n) = criticalRootRhs b c p σ n at hn
  rw [Real.logPower, hexp]
  calc
    _ = -(β n ^ ((3 * p + 1) / p)) * Real.log (β n) := by ring
    _ = _ := hn
    _ = _ := by
      simp only [criticalRootRhs, varianceConstant, Nat.cast_ofNat, Real.rpow_neg_one, noiseLevel]
      norm_num only
      field_simp

/-- In the exact power-law risk model with positive scales, `p, q > 1`, and
`2 * p - q = -1`, the spectral risk at an eventually positive optimal parameter
is asymptotic to the critical error benchmark evaluated at the supplied positive
critical root sequence `β` tending to zero. -/
lemma risk_critical :
    (fun n ↦ SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n) (α n)) ~[atTop]
      criticalErrorBenchmark c p σ β := by
  have hz := optimality_tendsto_zero hb hc hp hq hmodel hmin hpos
  have hp0 : 0 < p := by linarith
  have hD : 0 < b / (c ^ 2 * p) := div_pos hb (mul_pos (sq_pos_of_pos hc) hp0)
  have hB₂ := bias_critical_tendsto (b := b) hc hp0 (j := 2) (by norm_num; linarith) hs hz hpos
  have hB₃ := bias_critical_tendsto (b := b) hc hp0 (j := 3) (by norm_num; linarith) hs hz hpos
  have hlog := Real.tendsto_neg_log_of_pos hz hpos
  have hBn : ∀ᶠ n in atTop, biasFactor b c p q 3 (α n) ≠ 0 := by
    filter_upwards [hB₃.eventually (lt_mem_nhds hD)] with n hn
    intro heq
    simp [heq] at hn
  have hratio : Tendsto (fun n ↦ biasFactor b c p q 2 (α n) /
      biasFactor b c p q 3 (α n)) atTop (𝓝 1) := by
    have ht := hB₂.div hB₃ hD.ne'
    simp only [div_self hD.ne'] at ht
    apply ht.congr'
    filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with n hn
    change (biasFactor b c p q 2 (α n) / (-Real.log (α n))) /
      (biasFactor b c p q 3 (α n) / (-Real.log (α n))) = _
    field_simp [ne_of_lt (neg_pos.1 hn)]
  have heq := risk_equivalent_of_bias_ratio hb hc hp hq hσ hmodel hmin hpos (fun n ↦ (hβpos n).le)
    (parameter_critical hb hc hp hq hσ hmodel hmin hpos hs hroot hβpos hβzero) zero_le_one hBn hratio
  apply heq.congr_right
  apply Eventually.of_forall
  intro n
  simp only [criticalErrorBenchmark, errorConstantC4, varianceConstant, Nat.cast_ofNat, noiseLevel, neg_div]
  norm_num only
  ring

end Critical

end TikhonovEstimation.PowerRisk
