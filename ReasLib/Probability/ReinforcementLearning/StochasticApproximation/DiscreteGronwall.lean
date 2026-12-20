/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Analysis.ODE.DiscreteGronwall
import ReasLib.Probability.ReinforcementLearning.Defs

/-!
# Discrete Grönwall inequalities

Discrete Grönwall bounds for stochastic approximation recurrences.
-/

open Finset

namespace StochasticApproximation

variable {u b c : ℕ → ℝ}

/-- An affine upper recurrence with nonnegative growth increments gives a discrete Grönwall
bound. The initial value is weighted by the full product of the factors `1 + c i`, and each forcing
term `b k` is weighted by the tail product starting at `k + 1`. -/
theorem discrete_gronwall_prod
  {n₀ : ℕ}
  (hu : ∀ n ≥ n₀, u (n + 1) ≤ (1 + c n) * u n + b n)
  (hc : ∀ n ≥ n₀, c n ≥ 0) :
  ∀ n, n₀ ≤ n → u n ≤ u n₀ * ∏ i ∈ Ico n₀ n, (1 + c i) +
  ∑ k ∈ Ico n₀ n, b k * ∏ i ∈ Ico (k + 1) n, (1 + c i) := by
  intro n hn
  exact _root_.discrete_gronwall_prod_general (c := fun i => 1 + c i) hu
    (fun i hi => add_nonneg zero_le_one (hc i hi)) hn

end StochasticApproximation
