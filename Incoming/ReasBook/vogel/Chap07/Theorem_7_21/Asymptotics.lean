/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module
public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk.Rates
import ReasLib.Analysis.SpecialFunctions.Pow

/-!
# Asymptotics of the power-law Tikhonov risk

The checks record the coefficient identities, parameter equivalents, and
spectral risk equivalents in the nonsaturated, saturated, and critical regimes.
-/

open Filter Asymptotics TikhonovEstimation TikhonovEstimation.PowerRisk
open scoped Topology

#check (_root_.TikhonovEstimation.PowerRisk.biasConstant_pos :
  ∀ {b c p q : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hp : 1 < p) (hq : 1 < q) (hs : -1 < 2 * p - q)
    (j : ℕ) (hj : j = 2 ∨ j = 3),
    0 < biasConstant b c p q j)

#check (_root_.TikhonovEstimation.PowerRisk.varianceConstant_pos :
  ∀ {c p : ℝ} (hc : 0 < c) (hp : 1 < p)
    (j : ℕ) (hj : j = 2 ∨ j = 3),
    0 < varianceConstant c p j)

#check (_root_.TikhonovEstimation.PowerRisk.varianceConstant_div_biasConstant :
  ∀ {b c p q : ℝ} (hc : 0 < c),
    varianceConstant c p 3 / biasConstant b c p q 3 =
      c ^ (q / p) * KernelMoment.integral p 3 (2 * p) /
        (b * KernelMoment.integral p 3 (2 * p - q)))

#check (_root_.Asymptotics.isEquivalent_mul_rpow_of_div_tendsto :
  ∀ {R α β δ : ℕ → ℝ} {r C : ℝ}
    (hC : 0 < C) (hβ : ∀ n, 0 ≤ β n)
    (hparam : α ~[atTop] β)
    (hlim : Tendsto (fun n ↦ R n / (δ n * (α n) ^ (-r))) atTop (𝓝 C)),
    R ~[atTop] (fun n ↦ C * δ n * (β n) ^ (-r)))

#check (_root_.Real.mul_mul_scaled_rpow :
  ∀ {C A δ k r : ℝ} (hA : 0 < A) (hδ : 0 < δ),
    C * δ * (A * δ ^ k) ^ (-r) = C * A ^ (-r) * δ ^ (1 - k * r))

/- vogel | Chap07.Theorem_7_21 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_21.Asymptotics -/
#check (_root_.TikhonovEstimation.PowerRisk.parameter_nonsaturated :
  ∀ {objective : ℕ → ℝ → ℝ} {floor α : ℕ → ℝ} {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n) (hs : -1 < 2 * p - q),
    α ~[atTop] nonsaturatedParameterBenchmark b c p q σ)

#check (_root_.TikhonovEstimation.PowerRisk.risk_nonsaturated :
  ∀ {objective : ℕ → ℝ → ℝ} {floor α : ℕ → ℝ} {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n) (hs : -1 < 2 * p - q),
    (fun n ↦ SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n) (α n)) ~[atTop]
      nonsaturatedErrorBenchmark b c p q σ)

#check (_root_.TikhonovEstimation.PowerRisk.risk_equivalent_of_bias_ratio :
  ∀ {objective : ℕ → ℝ → ℝ} {floor α β : ℕ → ℝ}
    {b c p q σ T : ℝ} (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n) (hβ : ∀ n, 0 ≤ β n)
    (hparam : α ~[atTop] β) (hT : 0 ≤ T)
    (hBn : ∀ᶠ n in atTop, biasFactor b c p q 3 (α n) ≠ 0)
    (hBratio : Tendsto (fun n ↦ biasFactor b c p q 2 (α n) /
      biasFactor b c p q 3 (α n)) atTop (𝓝 T)),
    (fun n ↦ SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n) (α n)) ~[atTop]
      (fun n ↦ (varianceConstant c p 2 + varianceConstant c p 3 * T) * noiseLevel σ n *
        (β n) ^ (-((p + 1) / p))))

#check (_root_.TikhonovEstimation.PowerRisk.parameter_saturated :
  ∀ {objective : ℕ → ℝ → ℝ} {floor α : ℕ → ℝ} {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n) (hs : 2 * p - q < -1),
    α ~[atTop] saturatedParameterBenchmark c p σ (scalarSourceNormSq b c p q))

#check (_root_.TikhonovEstimation.PowerRisk.risk_saturated :
  ∀ {objective : ℕ → ℝ → ℝ} {floor α : ℕ → ℝ} {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n) (hs : 2 * p - q < -1),
    (fun n ↦ SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n) (α n)) ~[atTop]
      saturatedErrorBenchmark b c p q σ)

#check (_root_.TikhonovEstimation.PowerRisk.parameter_critical :
  ∀ {objective : ℕ → ℝ → ℝ} {floor α β : ℕ → ℝ} {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n) (hs : 2 * p - q = -1)
    (hroot : IsCriticalBenchmark b c p σ β) (hβpos : ∀ n, 0 < β n)
    (hβzero : Tendsto β atTop (𝓝 0)),
    α ~[atTop] β)

#check (_root_.TikhonovEstimation.PowerRisk.risk_critical :
  ∀ {objective : ℕ → ℝ → ℝ} {floor α β : ℕ → ℝ} {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n) (hs : 2 * p - q = -1)
    (hroot : IsCriticalBenchmark b c p σ β) (hβpos : ∀ n, 0 < β n)
    (hβzero : Tendsto β atTop (𝓝 0)),
    (fun n ↦ SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n) (α n)) ~[atTop]
      criticalErrorBenchmark c p σ β)
