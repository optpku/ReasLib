/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk.Asymptotics
public import ReasLib.Analysis.InverseProblems.Tikhonov.Objective
public import ReasLib.Optimization.Optimality.OptimalFamily
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Optimal parameters for Tikhonov power-law risk

The exact sequence risk model uses noise variance normalized by sample size.
Eventually positive optimal parameter families satisfy the cubic moment balance
and converge to zero.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace TikhonovEstimation.PowerRisk

/-- The noise variance σ² divided by the sample size, with value zero at sample size zero. -/
@[expose] def noiseLevel (σ : ℝ) (n : ℕ) : ℝ := σ ^ 2 / (n : ℝ)

/-- Exact sequence-model risk with power-law coefficients and eigenvalues,
observational noise normalized by `1/n`, and a parameter-independent floor at
each sample size. The identity holds for every positive candidate parameter at
all sufficiently large sample sizes. -/
@[expose] def HasPowerRiskModel (objective : ℕ → ℝ → ℝ) (floor : ℕ → ℝ)
    (b c p q σ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ x, 0 < x → objective n x = floor n +
    SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n) x

/-- The normalized noise variance is nonnegative at every sample size. -/
lemma noiseLevel_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ noiseLevel σ n := by
  dsimp [noiseLevel]
  positivity

/-- A positive noise amplitude gives strictly positive normalized noise variance
for all sufficiently large sample sizes. -/
lemma noiseLevel_eventuallyPos {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n in atTop, 0 < noiseLevel σ n := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_pos (sq_pos_of_pos hσ) (by exact_mod_cast hn)

/-- The normalized noise variance tends to zero as the sample size tends to infinity. -/
lemma noiseLevel_tendsto (σ : ℝ) : Tendsto (noiseLevel σ) atTop (𝓝 0) := by
  have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (σ ^ 2)
  change Tendsto (fun n : ℕ ↦ σ ^ 2 / (n : ℝ)) atTop (𝓝 0)
  simpa [Function.comp_def, div_eq_mul_inv] using! ht

/-- For positive spectral scales and decay exponents exceeding one, an eventually
positive family minimizing the exact power-law risk model on the nonnegative
half-line satisfies the cubic bias–variance balance for all sufficiently large
sample sizes. -/
lemma stationary_of_optimality {objective : ℕ → ℝ → ℝ} {floor α : ℕ → ℝ}
    {b c p q σ : ℝ} (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n) :
    ∀ᶠ n in atTop, α n * biasFactor b c p q 3 (α n) =
      noiseLevel σ n * SeriesRisk.varianceMoment (powerSequence c p) 3 (α n) := by
  filter_upwards [hmodel, hpos] with n hmn hn
  have ha : ∀ k, 0 ≤ powerSequence b q k := fun k ↦ by
    dsimp [powerSequence]
    positivity
  have hd : ∀ k, 0 ≤ powerSequence c p k := fun k ↦ by
    dsimp [powerSequence]
    positivity
  have hlocal : IsLocalMin
      (SeriesRisk.risk (powerSequence b q) (powerSequence c p) (noiseLevel σ n)) (α n) := by
    change ∀ᶠ x in 𝓝 (α n), _ ≤ _
    filter_upwards [Ioi_mem_nhds hn] with x hx
    have hx0 : 0 < x := hx
    have hm := hmin n ((mem_admissibleParameters n x).2 hx0.le)
    change objective n (α n) ≤ objective n x at hm
    rw [hmn x hx, hmn (α n) hn] at hm
    linarith
  simpa only [biasMoment_eq hc, biasFactor] using
    (SeriesRisk.stationary ha hd (powerSequence_le hc (by linarith : 0 < p))
      (summable_powerSequence hq) (summable_powerSequence hp) hn hlocal)

/-- For positive spectral scales and decay exponents exceeding one, an eventually
positive family minimizing the exact power-law risk model on the nonnegative
half-line tends to zero as the sample size tends to infinity. -/
lemma optimality_tendsto_zero {objective : ℕ → ℝ → ℝ} {floor α : ℕ → ℝ}
    {b c p q σ : ℝ} (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q)
    (hmodel : HasPowerRiskModel objective floor b c p q σ)
    (hmin : ParameterChoice.IsOptimalParameterFamily objective admissibleParameters α)
    (hpos : ∀ᶠ n in atTop, 0 < α n) : Tendsto α atTop (𝓝 0) := by
  have hstat := stationary_of_optimality hb hc hp hq hmodel hmin hpos
  apply SeriesRisk.stationary_tendsto_zero
    (a := powerSequence b q) (d := powerSequence c p) (c := c)
    (fun k ↦ by dsimp [powerSequence]; positivity)
    (fun k ↦ by dsimp [powerSequence]; positivity)
    (powerSequence_le hc (by linarith : 0 < p)) (by simpa [powerSequence] using hb)
    (by simpa [powerSequence] using hc) (summable_powerSequence hq) (summable_powerSequence hp)
    hpos (Eventually.of_forall (noiseLevel_nonneg σ)) (noiseLevel_tendsto σ)
  simpa only [biasMoment_eq hc, biasFactor] using hstat
end TikhonovEstimation.PowerRisk
