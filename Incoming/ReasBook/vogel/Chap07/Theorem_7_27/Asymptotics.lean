/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.DiscrepancyAsymptotics

/-!
# Tikhonov discrepancy asymptotics

The shared sequence-model API gives the scalar discrepancy balance and its
three asymptotic regimes.
-/

open Filter Asymptotics
open scoped Topology
open TikhonovDiscrepancy TikhonovDiscrepancy.SequenceModel
open TikhonovEstimation.PowerRisk

/- vogel | Chap07.Theorem_7_27 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_27.Asymptotics
Curtis R. Vogel, Computational Methods for Inverse Problems, Chapter 7.
Source formalization from ReasBook.
-/
#check (_root_.TikhonovDiscrepancy.SequenceModel.nonsaturated :
  ∀ {b c p q σ : ℝ} {α : ℕ → ℝ},
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ → -1 < p - q → HasBalance b c p q σ α →
    α ~[atTop] nonsaturatedParameterBenchmark b c p q σ)

#check (_root_.TikhonovDiscrepancy.SequenceModel.critical :
  ∀ {b c p q σ : ℝ} {α : ℕ → ℝ},
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ → p - q = -1 → HasBalance b c p q σ α →
    α ~[atTop] betaDiscrep b c p σ)

#check (_root_.TikhonovDiscrepancy.SequenceModel.saturated :
  ∀ {b c p q σ T : ℝ} {α : ℕ → ℝ},
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ → p - q < -1 → HasBalance b c p q σ α →
    source b c p q = T → 0 < T →
    α ~[atTop] saturatedParameterBenchmark c p σ T)

#check (_root_.TikhonovDiscrepancy.SequenceModel.summable_bias :
  ∀ {b c p q x : ℝ},
    0 < b → 0 < c → 1 < p → 1 < q → 0 < x →
    Summable (fun k ↦ powerSequence b q k * powerSequence c p k /
      (powerSequence c p k + x) ^ 2))

#check (_root_.TikhonovDiscrepancy.SequenceModel.noise_term_bound :
  ∀ {d x : ℝ},
    0 ≤ d → 0 < x →
    d * (2 * x + d) / (d + x) ^ 2 ≤ (2 / x) * d)

#check (_root_.TikhonovDiscrepancy.SequenceModel.summable_noise :
  ∀ {c p x : ℝ},
    0 < c → 1 < p → 0 < x →
    Summable (fun k ↦ powerSequence c p k * (2 * x + powerSequence c p k) /
      (powerSequence c p k + x) ^ 2))

#check (_root_.TikhonovDiscrepancy.SequenceModel.balance_tendsto_zero :
  ∀ {b c p q σ : ℝ} {α : ℕ → ℝ},
    0 < b → 0 < c → 1 < p → 1 < q → HasBalance b c p q σ α →
    Tendsto α atTop (𝓝 0))

#check (_root_.TikhonovDiscrepancy.SequenceModel.bias_eq :
  ∀ {b c p q x : ℝ},
    0 < c →
    bias b c p q x = (b / c) * KernelMoment.series p 2 (p - q) (x / c))

#check (_root_.TikhonovDiscrepancy.SequenceModel.noise_eq :
  ∀ {c p x : ℝ},
    0 < c → 1 < p → 0 < x →
    noise c p x = 2 * (x / c) * KernelMoment.series p 2 p (x / c) + KernelMoment.series p 2 0 (x / c))

#check (_root_.TikhonovDiscrepancy.SequenceModel.noiseConstant_pos :
  ∀ {c p : ℝ},
    0 < c → 1 < p →
    0 < noiseConstant c p)

#check (_root_.TikhonovDiscrepancy.SequenceModel.noise_normalized_tendsto :
  ∀ {c p : ℝ} {α : ℕ → ℝ},
    0 < c → 1 < p → Tendsto α atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < α n) →
    Tendsto (fun n ↦ α n ^ (1 / p) * noise c p (α n)) atTop
      (𝓝 (noiseConstant c p)))

#check (_root_.TikhonovDiscrepancy.SequenceModel.divided_noise_tendsto :
  ∀ {c p : ℝ} {α : ℕ → ℝ},
    0 < c → 1 < p → Tendsto α atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < α n) →
    Tendsto (fun n ↦ α n ^ (1 + 1 / p) * (noise c p (α n) / α n)) atTop
      (𝓝 (noiseConstant c p)))

#check (_root_.TikhonovDiscrepancy.SequenceModel.divided_balance :
  ∀ {b c p q σ : ℝ} {α : ℕ → ℝ},
    HasBalance b c p q σ α →
    ∀ᶠ n in atTop, α n * bias b c p q (α n) =
      noiseLevel σ n * (noise c p (α n) / α n))

#check (_root_.TikhonovDiscrepancy.SequenceModel.bias :
  ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)

#check (_root_.TikhonovDiscrepancy.SequenceModel.noise :
  ℝ → ℝ → ℝ → ℝ)

#check (_root_.TikhonovDiscrepancy.SequenceModel.HasBalance :
  ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → Prop)

#check (_root_.TikhonovDiscrepancy.SequenceModel.noiseConstant :
  ℝ → ℝ → ℝ)

#check (_root_.TikhonovDiscrepancy.SequenceModel.source :
  ℝ → ℝ → ℝ → ℝ → ℝ)
