/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk.Asymptotics
public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Asymptotics
public import ReasLib.Analysis.SpecialFunctions.Logarithm

/-!
# Small-parameter moment limits for Tikhonov risk

This module records the kernel rescaling and the power, logarithmic, and
saturated limits used in the power-law risk analysis.
-/

public section

open Filter
open scoped Topology

namespace TikhonovEstimation.PowerRisk

/- vogel | Chap07.Theorem_7_21 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_21.MomentLimits
Power-normalized limit of the rescaled discrete kernel moment.
-/
#check (_root_.KernelMoment.normalized_series_tendsto :
  ∀ {α : ℕ → ℝ} {p s c : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 0 < p) (hs : -1 < s)
    (hd : 0 < (j : ℝ) * p - s - 1)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n),
    Tendsto (fun n ↦ (α n) ^ ((s + 1) / p) * KernelMoment.series p j s (α n / c)) atTop
      (𝓝 (c ^ ((s + 1) / p) * KernelMoment.integral p j s)))

#check (_root_.KernelMoment.series_eq_quadrature_rescaled :
  ∀ {p s c x : ℝ} {j : ℕ} (hc : 0 < c) (hp : 0 < p) (hx : 0 < x),
    KernelMoment.series p j s (x / c) =
      c ^ ((s + 1) / p) * x ^ (-((s + 1) / p)) *
        KernelMoment.quadratureSeries p j s ((x / c) ^ (1 / p)))

#check (_root_.Real.tendsto_neg_log_of_pos (l := (atTop : Filter ℕ)) :
  ∀ {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0))
    (hαpos : ∀ᶠ n in atTop, 0 < α n),
    Tendsto (fun n ↦ -Real.log (α n)) atTop atTop)

#check (_root_.KernelMoment.critical_series_tendsto :
  ∀ {α : ℕ → ℝ} {c p : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 0 < p) (hj : 0 < (j : ℝ) * p)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n),
    Tendsto (fun n ↦ KernelMoment.series p j (-1) (α n / c) / (-Real.log (α n)))
      atTop (𝓝 (1 / p)))

#check (_root_.TikhonovEstimation.PowerRisk.source_pos :
  ∀ {b c p q : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 2 * p - q < -1),
    0 < TikhonovEstimation.scalarSourceNormSq b c p q)

#check (_root_.TikhonovEstimation.PowerRisk.biasFactor :
  ℝ → ℝ → ℝ → ℝ → ℕ → ℝ → ℝ)

#check (_root_.TikhonovEstimation.PowerRisk.biasConstant :
  ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)

#check (_root_.TikhonovEstimation.PowerRisk.varianceConstant :
  ℝ → ℝ → ℕ → ℝ)

#check (_root_.TikhonovEstimation.PowerRisk.bias_normalized_tendsto :
  ∀ {α : ℕ → ℝ} {b c p q : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hj : j = 2 ∨ j = 3)
    (hs : -1 < 2 * p - q)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n),
    Tendsto (fun n ↦ (α n) ^ ((2 * p - q + 1) / p) * biasFactor b c p q j (α n))
      atTop (𝓝 (biasConstant b c p q j)))

#check (_root_.TikhonovEstimation.PowerRisk.variance_normalized_tendsto :
  ∀ {α : ℕ → ℝ} {c p : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 1 < p) (hj : j = 2 ∨ j = 3)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n),
    Tendsto (fun n ↦ (α n) ^ ((((j : ℝ) - 1) * p + 1) / p) *
      SeriesRisk.varianceMoment (TikhonovEstimation.PowerRisk.powerSequence c p) j (α n)) atTop
      (𝓝 (varianceConstant c p j)))

#check (_root_.TikhonovEstimation.PowerRisk.bias_critical_tendsto :
  ∀ {α : ℕ → ℝ} {b c p q : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 0 < p) (hj : 0 < (j : ℝ) * p) (hs : 2 * p - q = -1)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n),
    Tendsto (fun n ↦ biasFactor b c p q j (α n) / (-Real.log (α n)))
      atTop (𝓝 (b / (c ^ 2 * p))))

#check (_root_.TikhonovEstimation.PowerRisk.bias_saturated_tendsto :
  ∀ {α : ℕ → ℝ} {b c p q : ℝ} {j : ℕ}
    (hc : 0 < c) (hs : 2 * p - q < -1) (hα : Tendsto α atTop (𝓝 0))
    (hαpos : ∀ᶠ n in atTop, 0 < α n),
    Tendsto (fun n ↦ biasFactor b c p q j (α n)) atTop
      (𝓝 (TikhonovEstimation.scalarSourceNormSq b c p q)))

theorem negLog_tendsto {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0))
    (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ -Real.log (α n)) atTop atTop :=
  Real.tendsto_neg_log_of_pos hα hαpos

theorem normalized_moment_tendsto {α : ℕ → ℝ} {p s c : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 0 < p) (hs : -1 < s)
    (hd : 0 < (j : ℝ) * p - s - 1)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ (α n) ^ ((s + 1) / p) * KernelMoment.series p j s (α n / c)) atTop
      (𝓝 (c ^ ((s + 1) / p) * KernelMoment.integral p j s)) :=
  KernelMoment.normalized_series_tendsto hc hp hs hd hα hαpos

theorem critical_moment_tendsto {α : ℕ → ℝ} {c p : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 0 < p) (hj : 0 < (j : ℝ) * p)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ KernelMoment.series p j (-1) (α n / c) / (-Real.log (α n)))
      atTop (𝓝 (1 / p)) :=
  KernelMoment.critical_series_tendsto hc hp hj hα hαpos

end TikhonovEstimation.PowerRisk
