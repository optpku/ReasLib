/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.SeriesRisk
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import ReasLib.Analysis.InverseProblems.NoiseAmplification
public import ReasLib.Analysis.InverseProblems.Tikhonov.Objective
public import ReasLib.Analysis.InverseProblems.WeightedSourceSeries
public import ReasLib.Analysis.InverseProblems.Tikhonov.Benchmark

/-!
# Tikhonov spectral series risk

The series definitions and laws record the spectral risk component of Tikhonov
parameter selection.
-/

open Filter TikhonovEstimation.SeriesRisk
open scoped Topology BigOperators

/- vogel | Chap07.Theorem_7_21 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_21.SeriesRisk -/
#check (_root_.TikhonovEstimation.SeriesRisk.risk : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ)

#check (_root_.TikhonovEstimation.SeriesRisk.biasMoment : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ)

#check (_root_.TikhonovEstimation.SeriesRisk.varianceMoment : (ℕ → ℝ) → ℕ → ℝ → ℝ)

#check (@_root_.TikhonovEstimation.SeriesRisk.term_hasDerivAt :
  ∀ {a d δ x : ℝ} (_ : d + x ≠ 0),
    HasDerivAt (fun y ↦ (y ^ 2 * a + δ * d) / (d + y) ^ 2)
      (2 * (x * a * d - δ * d) / (d + x) ^ 3) x)

#check (@_root_.TikhonovEstimation.SeriesRisk.summable_terms :
  ∀ {a d : ℕ → ℝ} (_ : ∀ k, 0 ≤ a k) (_ : ∀ k, 0 ≤ d k)
    (_ : Summable a) (_ : Summable d) {δ x : ℝ} (_ : 0 < x),
    Summable (fun k ↦ (x ^ 2 * a k + δ * d k) / (d k + x) ^ 2))

#check (@_root_.TikhonovEstimation.SeriesRisk.hasDerivAt_risk :
  ∀ {a d : ℕ → ℝ} {c : ℝ}
    (_ : ∀ k, 0 ≤ a k) (_ : ∀ k, 0 ≤ d k) (_ : ∀ k, d k ≤ c)
    (_ : Summable a) (_ : Summable d) {δ x : ℝ} (_ : 0 < x),
    HasDerivAt (risk a d δ)
      (∑' k, 2 * (x * a k * d k - δ * d k) / (d k + x) ^ 3) x)

#check (@_root_.TikhonovEstimation.SeriesRisk.summable_biasMoment :
  ∀ {a d : ℕ → ℝ} {c x : ℝ}
    (_ : ∀ k, 0 ≤ a k) (_ : ∀ k, 0 ≤ d k) (_ : ∀ k, d k ≤ c)
    (_ : Summable a) (_ : 0 < x),
    Summable (fun k ↦ a k * d k / (d k + x) ^ 3))

#check (@_root_.TikhonovEstimation.SeriesRisk.summable_varianceMoment :
  ∀ {d : ℕ → ℝ} {x : ℝ}
    (_ : ∀ k, 0 ≤ d k) (_ : Summable d) (_ : 0 < x) (j : ℕ),
    Summable (fun k ↦ d k / (d k + x) ^ j))

#check (@_root_.TikhonovEstimation.SeriesRisk.stationary :
  ∀ {a d : ℕ → ℝ} {c δ x : ℝ}
    (_ : ∀ k, 0 ≤ a k) (_ : ∀ k, 0 ≤ d k) (_ : ∀ k, d k ≤ c)
    (_ : Summable a) (_ : Summable d) (_ : 0 < x)
    (_ : IsLocalMin (risk a d δ) x),
    x * biasMoment a d x = δ * varianceMoment d 3 x)

#check (@_root_.TikhonovEstimation.SeriesRisk.risk_eq_split :
  ∀ {a d : ℕ → ℝ} (_ : ∀ k, 0 ≤ a k) (_ : ∀ k, 0 ≤ d k)
    (_ : Summable a) (_ : Summable d) {δ x : ℝ} (_ : 0 < x),
    risk a d δ x = x ^ 2 * (∑' k, a k / (d k + x) ^ 2) +
      δ * varianceMoment d 2 x)

#check (@_root_.TikhonovEstimation.SeriesRisk.stationary_tendsto_zero :
  ∀ {a d : ℕ → ℝ} {c : ℝ}
    (_ : ∀ k, 0 ≤ a k) (_ : ∀ k, 0 ≤ d k) (_ : ∀ k, d k ≤ c)
    (_ : 0 < a 0) (_ : 0 < d 0) (_ : Summable a) (_ : Summable d)
    {α δ : ℕ → ℝ} (_ : ∀ᶠ n in atTop, 0 < α n)
    (_ : ∀ᶠ n in atTop, 0 ≤ δ n) (_ : Tendsto δ atTop (𝓝 0))
    (_ : ∀ᶠ n in atTop, α n * biasMoment a d (α n) =
      δ n * varianceMoment d 3 (α n)),
    Tendsto α atTop (𝓝 0))
