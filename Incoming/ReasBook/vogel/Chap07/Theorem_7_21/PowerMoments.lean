/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import ReasLib.Analysis.InverseProblems.NoiseAmplification
public import ReasLib.Analysis.InverseProblems.Tikhonov.Benchmark
public import ReasLib.Analysis.InverseProblems.Tikhonov.Objective
public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk
public import ReasLib.Analysis.InverseProblems.WeightedSourceSeries
public import ReasLib.Analysis.SpecialFunctions.KernelMomentEvaluation
public import ReasLib.Analysis.SpecialFunctions.KernelQuadrature
import Mathlib.Tactic.Linarith

/-!
# Power-law moments for Tikhonov risk

The kernel series and spectral risk identities give the moments used in the
small-parameter analysis. This module retains the coefficient, eigenvalue,
and source-quantity forms used in that analysis.
-/

public section

noncomputable section

open Filter
open scoped Topology

/- vogel | Chap07.Theorem_7_21 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_21.PowerMoments
Strict positivity of the power-law kernel integral under its convergence inequalities.
-/
#check (_root_.KernelMoment.integral_pos :
  ∀ {p s : ℝ} {j : ℕ}, 0 < s + 1 → 0 < (j : ℝ) * p - s - 1 →
    0 < KernelMoment.integral p j s)

namespace TikhonovEstimation.PowerRisk

@[expose, reducible] def coeff (b q : ℝ) (k : ℕ) : ℝ := b * ((k : ℝ) + 1) ^ (-q)

@[expose, reducible] def eigenvalue (c p : ℝ) (k : ℕ) : ℝ := c * ((k : ℝ) + 1) ^ (-p)

@[expose, reducible] def moment (p : ℝ) (j : ℕ) (s ρ : ℝ) : ℝ :=
  KernelMoment.series p j s ρ

@[expose] def source (b c p q : ℝ) : ℝ :=
  scalarSourceNormSq b c p q

example (b q : ℝ) : coeff b q = powerSequence b q := rfl

example (c p : ℝ) : eigenvalue c p = powerSequence c p := rfl

lemma coeff_summable {b q : ℝ} (hq : 1 < q) : Summable (coeff b q) :=
  summable_powerSequence (scale := b) hq

lemma eigenvalue_summable {c p : ℝ} (hp : 1 < p) : Summable (eigenvalue c p) :=
  summable_powerSequence (scale := c) hp

lemma eigenvalue_le {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (k : ℕ) :
    eigenvalue c p k ≤ c :=
  powerSequence_le hc hp k

lemma moment_eq_quadrature {p s h : ℝ} {j : ℕ} (hh : 0 < h) :
    moment p j s (h ^ p) = h ^ (-s - 1) * KernelMoment.quadratureSeries p j s h :=
  KernelMoment.series_eq_quadrature hh

lemma step_tendsto {α : ℕ → ℝ} {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ (α n / c) ^ (1 / p)) atTop (𝓝[>] 0) :=
  rescaledStep_tendsto hc hp hα hαpos

lemma quadrature_tendsto {α : ℕ → ℝ} {p s : ℝ} {j : ℕ}
    (hs : -1 < s) (hd : 0 < (j : ℝ) * p - s - 1)
    (hα : Tendsto α atTop (𝓝[>] 0)) :
    Tendsto (fun n ↦ KernelMoment.quadratureSeries p j s (α n)) atTop
      (𝓝 (KernelMoment.integral p j s)) :=
  KernelMoment.quadrature_tendsto hs hd hα

lemma moment_saturated_tendsto {α : ℕ → ℝ} {p s : ℝ} {j : ℕ}
    (hs : s < -1) (hα : Tendsto α atTop (𝓝 0))
    (hαpos : ∀ᶠ n in atTop, 0 ≤ α n) :
    Tendsto (fun n ↦ moment p j s (α n)) atTop
      (𝓝 (∑' k : ℕ, ((k : ℝ) + 1) ^ s)) :=
  KernelMoment.series_tendsto_at_zero hs hα hαpos

lemma integral_pos {p s : ℝ} {j : ℕ} (hp : 0 < p)
    (hs : -1 < s) (hd : 0 < (j : ℝ) * p - s - 1) :
    0 < KernelMoment.integral p j s :=
  KernelMoment.integral_pos (by linarith only [hs]) hd

end TikhonovEstimation.PowerRisk
