/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module
public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk.Optimality

/-!
# Optimal parameters for Tikhonov power-law risk

The exact sequence-model risk gives a cubic moment balance and a vanishing
parameter limit for eventually positive optimal families.
-/

open Filter
open scoped Topology

namespace TikhonovEstimation.PowerRisk

#check (_root_.TikhonovEstimation.PowerRisk.noiseLevel : ℝ → ℕ → ℝ)

#check (_root_.TikhonovEstimation.PowerRisk.HasPowerRiskModel :
  (ℕ → ℝ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)

#check (_root_.TikhonovEstimation.PowerRisk.noiseLevel_nonneg :
  ∀ (σ : ℝ) (n : ℕ), 0 ≤ noiseLevel σ n)

#check (_root_.TikhonovEstimation.PowerRisk.noiseLevel_eventuallyPos :
  ∀ {σ : ℝ} (hσ : 0 < σ), ∀ᶠ n in atTop, 0 < noiseLevel σ n)

#check (_root_.TikhonovEstimation.PowerRisk.noiseLevel_tendsto :
  ∀ (σ : ℝ), Tendsto (noiseLevel σ) atTop (𝓝 0))

#check (_root_.TikhonovEstimation.PowerRisk.stationary_of_optimality :
  ∀ {objective : ℕ → ℝ → ℝ} {floor α : ℕ → ℝ} {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n),
    ∀ᶠ n in atTop, α n * biasFactor b c p q 3 (α n) =
      noiseLevel σ n * SeriesRisk.varianceMoment (powerSequence c p) 3 (α n))

/- vogel | Chap07.Theorem_7_21 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_21.Minimizer
Eventually positive optimal parameters converge to zero under the exact power-law risk model.
-/
#check (_root_.TikhonovEstimation.PowerRisk.optimality_tendsto_zero :
  ∀ {objective : ℕ → ℝ → ℝ} {floor α : ℕ → ℝ} {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n), Tendsto α atTop (𝓝 0))

end TikhonovEstimation.PowerRisk
